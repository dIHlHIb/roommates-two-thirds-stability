import Counting
namespace Room.Stars
noncomputable section

abbrev Plan (n : Nat) := V n → Option (V n)
abbrev Rank (n : Nat) := V n → V n → Nat

variable {n : Nat} {m : Plan n} {x y c : V n} {p : Rank n}

def Center (m : Plan n) (c : V n) := ∃ x, m x = some c
def Leaf (m : Plan n) (x : V n) := m x ≠ none
def Free (m : Plan n) (x : V n) := ¬Center m x ∧ m x = none
def load (m : Plan n) (c : V n) := card fun x => m x = some c
def size (m : Plan n) := card (Center m) + card (Leaf m)
def Reject (p : Rank n) (m : Plan n) (x c : V n) :=
  ∀ b, m b = some c → p c x ≤ p c b
def Guard (p : Rank n) (m : Plan n) (x y : V n) :=
  ∀ c, p x y < p x c → Center m c ∧ Reject p m x c

structure Loose (p : Rank n) (m : Plan n) : Prop where
  cap : ∀ c, load m c ≤ 2
  top : ∀ x y, m x = some y → m y = none
  safe : ∀ x y, m x = some y → ∀ c, p x y < p x c → m c = none ∧ Reject p m x c

structure Tight (p : Rank n) (m : Plan n) : Prop extends Loose p m where
  guard : ∀ x y, m x = some y → Guard p m x y

theorem center (e : m x = some c) : Center m c := ⟨_,e⟩
theorem leaf (e : m x = some c) : Leaf m x := by simp [Leaf,e]
theorem Loose.root (g : Loose p m) (h : Center m c) : m c = none := by
  obtain ⟨a,e⟩ := h
  exact g.top a c e
theorem Loose.notCenter (g : Loose p m) (e : m x = some c) : ¬Center m x :=
  fun h => leaf e (g.root h)

theorem loadPos (h : Center m c) : 1 ≤ load m c := by
  obtain ⟨x,hx⟩ := h
  exact pos (P:=fun a => m a = some c) hx

theorem loadZero (h : ¬ Center m c) : load m c = 0 := by
  have e : ∀ x, m x ≠ some c := fun x u => h ⟨_,u⟩
  simp [load,card,e]

theorem capSize (m : Plan n) : size m ≤ 2*n := by
  have b (P : V n → Prop) : card P ≤ n := by
    exact Nat.le_trans (le (g:=fun _ => 1) (fun _ => mark_le _)) (Nat.le_of_eq ones)
  unfold size; have := b (Center m); have := b (Leaf m); omega

def put (m : Plan n) (x : V n) (v : Option (V n)) : Plan n :=
  fun j => if j = x then v else m j

@[simp] theorem putSelf (v) : put m x v x = v := by simp [put]
@[simp] theorem putOther (v) (h : y ≠ x) : put m x v y = m y := if_neg h

theorem updateLoad (m : Plan n) (x : V n) (v) (c : V n) :
    load (put m x v) c + mark (m x = some c) = load m c + mark (v = some c) := by
  have h := edit (f:=fun j => mark (put m x v j = some c))
    (g:=fun j => mark (m j = some c)) x (fun j ne => by simp [ne])
  simp only [putSelf] at h
  exact h

theorem updateLeaves (m : Plan n) (x : V n) (v) :
    card (Leaf (put m x v)) + mark (m x ≠ none) = card (Leaf m) + mark (v ≠ none) := by
  have h := edit (f:=fun j => mark (put m x v j ≠ none))
    (g:=fun j => mark (m j ≠ none)) x (fun j ne => by simp [ne])
  simp only [putSelf] at h
  exact h

def position (p : Rank n) (m : Plan n) (x : V n) := (m x).elim 0 (p x)

theorem posBound (p : Rank n) (m : Plan n) :
    total (position p m) ≤ total (fun i => total (p i)) := by
  apply le
  intro i
  unfold position; cases m i with
  | none => exact Nat.zero_le _
  | some c => exact term _ c

theorem updatePos (p : Rank n) (m : Plan n) (x : V n) (v) :
    total (position p (put m x v)) + position p m x =
      total (position p m) + v.elim 0 (p x) := by
  have h := edit (f:=position p (put m x v)) (g:=position p m) x
    (fun j ne => by unfold position; rw [putOther _ ne])
  unfold position at *
  rw [putSelf] at h
  exact h

theorem loadTotal (m : Plan n) : total (load m) = card (Leaf m) := by
  unfold load card
  rw [cross (fun c x => mark (m x = some c))]
  apply congrArg total
  funext i
  cases h : m i with
  | none => simp [Leaf,h]
  | some y =>
    have e : (fun j => mark (some y = some j)) = (fun j => mark (j = y)) := by
      funext j; simp [eq_comm]
    simp only [e,Leaf,h]
    exact (singleton y).trans (yes (by simp)).symm

end
end Room.Stars

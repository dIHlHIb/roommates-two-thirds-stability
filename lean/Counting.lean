import Room

namespace Room.Stars

abbrev V := Fin
variable {n : Nat}

def total (f : V n → Nat) := sum (fun i => if h : i < n then f ⟨i,h⟩ else 0) n

theorem add (f g : V n → Nat) :
    total (fun i => f i + g i) = total f + total g := by
  unfold total
  rw [← plus]
  apply same
  intro i hi
  simp [hi]

theorem le {f g : V n → Nat} (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  apply mono
  intro i hi; simp [hi,h]

theorem zeroSum (n : Nat) : sum (fun _ => 0) n = 0 := by
  induction n <;> simp [sum, *]

@[simp] theorem zero : total (n:=n) (fun _ => 0) = 0 := by simp [total,zeroSum]
@[simp] theorem ones : total (n:=n) (fun _ => 1) = n := by
  have a : sum (fun _ => 1) n = n := by induction n <;> simp [sum, *]
  exact (same (fun i hi => by simp [hi] :
    ∀ i, ∀ hi : i < n, (if h : i < n then (1 : Nat) else 0) = 1)).trans a

theorem cross (f : V n → V n → Nat) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  let g := fun i j : Nat => if h : i < n then if k : j < n then f ⟨i,h⟩ ⟨j,k⟩ else 0 else 0
  have a : total (fun i => total (f i)) = sum (fun i => sum (g i) n) n := by
    apply same; intro i hi; simp [total,g,hi]
  rw [a,swap]
  apply same; intro j hj; simp [total,g,hj]

theorem point (a : V n) (k : Nat) :
    total (fun i => if i = a then k else 0) = k := by
  refine Eq.trans ?_ (delta (fun _ => k) a.val n a.isLt)
  apply same; intro i hi
  simp [hi,Fin.ext_iff]

theorem edit {f g : V n → Nat} (i : V n) (h : ∀ j, j ≠ i → f j = g j) :
    total f + g i = total g + f i := by
  have e : (fun j => f j + (if j = i then g i else 0)) =
      (fun j => g j + (if j = i then f i else 0)) := by
    funext j
    by_cases a : j = i
    · simp [a,Nat.add_comm]
    simp [a,h j a]
  have b := congrArg total e
  rw [add,add,point,point] at b
  exact b

theorem term (f : V n → Nat) (x : V n) : f x ≤ total f := by
  calc
    _ = total (fun i => if i = x then f x else 0) := (point _ _).symm
    _ ≤ _ := le (by intro i; by_cases a : i = x <;> simp [a])

open Classical in
noncomputable def mark (P : Prop) : Nat := if P then 1 else 0
noncomputable def card (P : V n → Prop) := total fun i => mark (P i)

@[simp] theorem yes {P : Prop} (h : P) : mark P = 1 := by simp [mark,h]
@[simp] theorem no {P : Prop} (h : ¬P) : mark P = 0 := by simp [mark,h]
theorem mark_le (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> decide

theorem singleton (x : V n) : card (fun y => y = x) = 1 := by
  unfold card
  exact Eq.trans (congrArg total (show (fun y => mark (y = x)) = (fun y => if y = x then 1 else 0)
      by funext y; by_cases a : y = x <;> simp [a])) (point _ _)

theorem card_mono {P Q : V n → Prop} (h : ∀ i, P i → Q i) : card P ≤ card Q := by
  apply le
  intro i
  by_cases e : P i
  · rw [yes e,yes (h i e)]; decide
  simp [e]

theorem pos {P : V n → Prop} {x : V n} (h : P x) : 1 ≤ card P := by
  have := term (fun i => mark (P i)) x
  rwa [yes h] at this

theorem maxBound {X : Type} (P : X → Prop) (f : X → Nat)
    (ex : ∃ x, P x) (b : Nat) (h : ∀ x, P x → f x ≤ b) :
    ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  induction b with
  | zero =>
    obtain ⟨x,m⟩ := ex
    exact ⟨x,m,fun y u => Nat.le_trans (h y u) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases a : ∃ x, P x ∧ f x = b+1
    · obtain ⟨x,m,e⟩ := a
      exact ⟨x,m,fun y u => Nat.le_trans (h y u) (Nat.le_of_eq e.symm)⟩
    apply ih
    intro x hx
    have ne : f x ≠ b+1 := fun e => a ⟨x,hx,e⟩
    have := h x hx
    omega

theorem best (P : V n → Prop) (f : V n → Nat) (ex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f y ≤ f x :=
  maxBound P f ex (total f) (fun x _ => term f x)

end Room.Stars

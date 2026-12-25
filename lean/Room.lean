import Std
namespace Room
abbrev Score := Nat → Nat → Nat
abbrev Mate := Nat → Nat
def Match (n : Nat) (m : Mate) := ∀ i, i < n → m i < n ∧ m (m i) = i
def Legal (n : Nat) (p : Score) (m : Mate) :=
  Match n m ∧ ∀ i, i < n → m i = i ∨ 0 < p i (m i)
def Instance (n : Nat) (p : Score) :=
  (∀ i, i < n → p i i = 0) ∧ ∀ i j, i < n → j < n → (0 < p i j ↔ 0 < p j i)

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n

def vote (p : Score) (m a : Mate) (i : Nat) := if p i (m i) < p i (a i) then 1 else 0
def gains (n : Nat) (p : Score) (m a : Mate) := sum (vote p m a) n

theorem mono {f g n} (h : ∀ i, i < n → f i ≤ g i) : sum f n ≤ sum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sum,sum]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem plus (f g : Nat → Nat) (n) : sum (fun i => f i + g i) n = sum f n + sum g n := by
  induction n <;> simp only [sum, *] <;> omega
theorem swap (f : Nat → Nat → Nat) (n m) :
    sum (fun i => sum (f i) m) n = sum (fun j => sum (fun i => f i j) n) m := by
  induction n with
  | zero =>
    change 0 = sum (fun _ => 0) m
    induction m with
    | zero => rfl
    | succ m ih => rw [sum, ← ih]
  | succ n ih => simp only [sum,plus,ih]

theorem delta (f : Nat → Nat) (i n : Nat) (h : i < n) :
    sum (fun j => if j = i then f j else 0) n = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum]
    by_cases e : n = i
    · subst n
      have z (m : Nat) (hm : m ≤ i) : sum (fun j => if j = i then f j else 0) m = 0 := by
        induction m with
        | zero => rfl
        | succ m ih => rw [sum,ih (by omega), if_neg (by omega)]
      rw [z i (by omega), if_pos rfl, Nat.zero_add]
    rw [ih (by omega), if_neg e, Nat.add_zero]

theorem same {f g n} (h : ∀ i, i < n → f i = g i) : sum f n = sum g n :=
  Nat.le_antisymm (mono fun i hi => Nat.le_of_eq (h i hi)) (mono fun i hi => Nat.le_of_eq (h i hi).symm)

theorem reindex {n a} (h : Match n a) (f : Nat → Nat) :
    sum (fun i => f (a i)) n = sum f n := by
  have H : sum (fun i => f (a i)) n =
      sum (fun i => sum (fun j => if j = a i then f j else 0) n) n :=
    same fun i hi => (delta f (a i) n (h i hi).1).symm
  rw [H,swap]
  apply same; intro j hj
  have e : sum (fun i => if j = a i then f j else 0) n =
      sum (fun i => if i = a j then f j else 0) n := by
    apply same; intro i hi
    have eq : j = a i ↔ i = a j := by
      constructor
      · intro t; rw [t,(h i hi).2]
      intro t; rw [t,(h j hj).2]
    simp only [eq]
  exact e.trans (delta (fun _ => f j) (a j) n (h j hj).1)

-- Each unprotected endpoint has allowance one. An acceptable
-- edge may spend only the sum of its endpoints' allowances.
def Certificate (n : Nat) (p : Score) (m : Mate) (c : Nat → Nat) :=
  Legal n p m ∧ 3 * sum c n ≤ 2*n ∧
    ∀ i j, i < n → j < n → 0 < p i j →
      (if p i (m i) < p i j then 1 else 0) + (if p j (m j) < p j i then 1 else 0) ≤ c i + c j

theorem certified {n p m c} (h : Certificate n p m c) (ins : Instance n p)
    (a) (ha : Legal n p a) : gains n p m a ≤ 2*n/3 := by
  have b : sum (fun i => vote p m a i + vote p m a (a i)) n ≤ sum (fun i => c i + c (a i)) n := by
    apply mono; intro i hi
    unfold vote
    rw [(ha.1 i hi).2]
    rcases ha.2 i hi with e|e
    · rw [e,ins.1 i hi]; simp
    exact h.2.2 i _ hi (ha.1 i hi).1 e
  rw [plus,plus,reindex ha.1 (vote p m a),reindex ha.1 c] at b
  have := h.2.1; unfold gains; omega
#print axioms certified
end Room

-- Reports for the remaining results.
#print axioms Room.mono
#print axioms Room.plus
#print axioms Room.swap
#print axioms Room.delta
#print axioms Room.same
#print axioms Room.reindex

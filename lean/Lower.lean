import Room
namespace Room
theorem undo (n m : Nat) : n+m-n = m := by omega
theorem ge (n m : Nat) : ¬ n+m < n := by omega

def Forces (n k : Nat) := ∃ p, Instance n p ∧ ∀ m, Legal n p m →
  ∃ a, Legal n p a ∧ k ≤ gains n p m a

def join (n : Nat) (p q : Score) : Score := fun i j =>
  if i < n then (if j < n then p i j else 0) else
  if j < n then 0 else q (i-n) (j-n)

def pair (n : Nat) (a b : Mate) : Mate := fun i =>
  if i < n then a i else n + b (i-n)

theorem chunks (f : Nat → Nat) (n r) :
    sum f (n+r) = sum f n + sum (fun i => f (n+i)) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.add_succ,sum,ih,sum,Nat.add_assoc]

theorem combine {n r k t} (h : Forces n k) (g : Forces r t) : Forces (n+r) (k+t) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,g⟩ := g
  refine ⟨join n p q,⟨?_,?_⟩,?_⟩
  · intro i hi; unfold join; split
    · next e => simp [e,hp.1 _ e]
    next e => simp [e,hq.1 (i-n) (by omega)]
  · intro i j hi hj
    by_cases e : i < n <;> by_cases f : j < n <;> simp only [join,e,f,if_true,if_false]
    · exact hp.2 i j e f
    · exact hq.2 _ _ (by omega) (by omega)
  intro m hm
  have left (i) (hi : i < n) : m i < n := by
    rcases hm.2 i (by omega) with e|e
    · omega
    unfold join at e; rw [if_pos hi] at e; split at e <;> omega
  have right (i) (hi : i < r) : n ≤ m (n+i) := by
    rcases hm.2 (n+i) (by omega) with e|e
    · omega
    unfold join at e; rw [if_neg (by omega)] at e; split at e <;> omega
  let m' := fun i => m (n+i)-n
  have ml : Legal n p m := by
    refine ⟨fun i hi => ⟨left i hi,(hm.1 i (by omega)).2⟩,?_⟩
    intro i hi; simpa [join,hi,left i hi] using hm.2 i (by omega)
  have mr : Legal r q m' := by
    constructor
    · intro i hi
      have := right i hi
      have u := hm.1 (n+i) (by omega)
      unfold m'
      rw [Nat.add_sub_cancel' this,u.2]; omega
    intro i hi
    have a := right i hi
    have z := hm.2 (n+i) (by omega)
    rw [join,if_neg (by omega),if_neg (by omega),undo] at z
    unfold m'; omega
  obtain ⟨a,ha,ka⟩ := h m ml
  obtain ⟨b,hb,tb⟩ := g m' mr
  refine ⟨pair n a b,⟨?_,?_⟩,?_⟩
  · intro i hi
    unfold pair
    by_cases e : i < n
    · have u := ha.1 i e
      rw [if_pos e,if_pos u.1,u.2]; omega
    have u := hb.1 (i-n) (by omega)
    rw [if_neg e,if_neg (by omega),undo,u.2]; omega
  · intro i hi
    by_cases e : i < n
    · simpa [pair,join,e,(ha.1 i e).1] using ha.2 i e
    have u := hb.2 (i-n) (by omega)
    unfold pair join
    rw [if_neg e,if_neg e,if_neg (by omega),undo]; omega
  unfold gains at *
  rw [chunks]
  refine Nat.add_le_add (Nat.le_trans ka (mono ?_)) (Nat.le_trans tb (mono ?_))
  · intro i hi
    simp [vote,pair,join,hi,left i hi,(ha.1 i hi).1]
  intro i hi
  have z := right i hi
  simp [vote,pair,join,m',Nat.not_lt.mpr z,ge,undo]

-- The only acceptable neighbours in a cycle are the successor
-- and predecessor, in this order.
def cycleScore (n : Nat) : Score := fun i j =>
  if j = (i+1)%n then 2 else if i = (j+1)%n then 1 else 0

def ok (n : Nat) (p : Score) (m : Mate) :=
  (List.range n).all fun i => decide (m i < n ∧ m (m i) = i ∧ (m i = i ∨ 0 < p i (m i)))
theorem ok_iff {n p m} : ok n p m = true ↔ Legal n p m := by
  simp only [ok,List.all_eq_true,List.mem_range,decide_eq_true_eq,Legal,Match]
  constructor
  · intro h; exact ⟨fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩,fun i hi => (h i hi).2.2⟩
  intro h i hi; exact ⟨(h.1 i hi).1,(h.1 i hi).2,h.2 i hi⟩

def enumerate (n : Nat) : Nat → List Mate
  | 0 => [id]
  | i+1 => (enumerate n i).flatMap fun m =>
      (List.range n).map fun a j => if j = i then a else m j

theorem enumeration {n m} (h : Match n m) (i : Nat) (hi : i ≤ n) :
    ∃ a ∈ enumerate n i, ∀ j, j < i → a j = m j := by
  induction i with
  | zero => exact ⟨id,by simp [enumerate], by intros; omega⟩
  | succ i ih =>
    obtain ⟨a,ha,g⟩ := ih (by omega)
    refine ⟨fun j => if j = i then m i else a j,?_,?_⟩
    · rw [enumerate]
      exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨m i,List.mem_range.mpr (h i hi).1,rfl⟩⟩
    intro j hj; dsimp; split
    · next e => rw [e]
    exact g j (by omega)

def table (n k : Nat) (p : Score) :=
  ((List.range n).all fun i => (p i i == 0) && (List.range n).all fun j =>
    decide (0 < p i j ↔ 0 < p j i)) &&
  (enumerate n n).all fun m => !ok n p m ||
    (enumerate n n).any fun a => ok n p a && decide (k ≤ gains n p m a)

theorem validated {n k p} (h : table n k p = true) : Forces n k := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have g (i) (hi : i < n) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp a i (List.mem_range.mpr hi))
  refine ⟨p,⟨fun i hi => eq_of_beq (g i hi).1,fun i j hi hj =>
    of_decide_eq_true (List.all_eq_true.mp (g i hi).2 j (List.mem_range.mpr hj))⟩,?_⟩
  intro m hm
  obtain ⟨c,hc,e⟩ := enumeration hm.1 n (by omega)
  have l : Legal n p c := by
    constructor
    · intro i hi; rw [e i hi,e _ (hm.1 i hi).1]; exact hm.1 i hi
    intro i hi; rw [e i hi]; exact hm.2 i hi
  have z := List.all_eq_true.mp b c hc
  rw [ok_iff.mpr l,Bool.not_true,Bool.false_or] at z
  obtain ⟨d,_,u⟩ := List.any_eq_true.mp z
  obtain ⟨v,t⟩ := Bool.and_eq_true_iff.mp u
  refine ⟨d,ok_iff.mp v,Nat.le_trans (of_decide_eq_true t) (mono ?_)⟩
  intro i hi; unfold vote; rw [e i hi]; exact Nat.le_refl _

theorem triangle : Forces 3 2 := validated (p:=cycleScore 3) (by decide +kernel)
theorem five : Forces 5 3 := validated (p:=cycleScore 5) (by decide +kernel)

theorem sharp (n : Nat) (ne : n ≠ 2) : Forces n (2*n/3) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : n = 0
    · subst n; exact validated (p:=fun _ _ => 0) (by decide)
    by_cases b : n = 1
    · subst n; exact validated (p:=fun _ _ => 0) (by decide)
    by_cases c : n = 5
    · subst n; exact five
    have := combine triangle (ih (n-3) (by omega) (by omega))
    rw [show 3+(n-3) = n by omega,show 2+2*(n-3)/3 = 2*n/3 by omega] at this
    exact this
#print axioms triangle
#print axioms five
#print axioms sharp
end Room

-- Reports for the remaining results.
#print axioms Room.undo
#print axioms Room.ge
#print axioms Room.chunks
#print axioms Room.combine
#print axioms Room.ok_iff
#print axioms Room.enumeration
#print axioms Room.validated

import Extract
import Checks
namespace Room

def smallMate (n : Nat) (p : Score) : Mate :=
  fun i => if n = 2 ∧ 0 < p 0 1 then 1-i else i

theorem tiny {n p} (small : n ≤ 2) (ins : Instance n p) :
    Certificate n p (smallMate n p) (fun _ => 0) ∧ ∀ a, Legal n p a → gains n p (smallMate n p) a = 0 := by
  let m := fun i => if n = 2 ∧ 0 < p 0 1 then 1-i else i
  have top (i j) (hi : i < n) (hj : j < n) : p i j ≤ p i (m i) := by
    by_cases e : i = j
    · rw [← e,ins.1 _ hi]; omega
    have a : n = 2 := by omega
    have b := ins.2 0 1 (by omega) (by omega)
    rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      unfold m <;> split <;> simp <;> omega
  have hm : Legal n p m := by
    constructor
    · intro i hi
      by_cases e : n = 2 ∧ 0 < p 0 1 <;> simp [m,e] <;> omega
    intro i hi
    unfold m; split
    next a =>
      have b := ins.2 0 1 (by omega) (by omega)
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp <;> omega
    exact .inl rfl
  refine ⟨⟨hm,by rw [Stars.zeroSum]; omega,?_⟩,?_⟩
  · intro i j hi hj _
    simp [Nat.not_lt_of_le (top i j hi hj),Nat.not_lt_of_le (top j i hj hi)]; exact ⟨top _ _ hi hj,top _ _ hj hi⟩
  intro a ha
  exact Eq.trans (same (g:=fun _ => 0) (fun i hi =>
    if_neg (Nat.not_lt_of_le (top _ _ hi (ha.1 _ hi).1)))) (Stars.zeroSum _)

def Achieves (n : Nat) (p : Score) :=
  ∃ m c, Certificate n p m c ∧ ∀ a, Legal n p a → gains n p m a ≤ bound n

theorem upper {n : Nat} (p : Score) (ins : Instance n p) : Achieves n p := by
  by_cases e : n ≤ 2
  · obtain ⟨cert,z⟩ := tiny e ins
    exact ⟨_,_,cert,fun a ha => by rw [z a ha]; exact Nat.zero_le _⟩
  obtain ⟨s,g,b⟩ := Stars.stars (Stars.ranks p) (n:=n) (by omega) (fun i => ins.1 _ i.isLt)
  obtain ⟨f,q,_⟩ := Stars.choices (Stars.ranks p) s
  have cert := Stars.extract ins g q b
  refine ⟨_,_,cert,fun a ha => ?_⟩
  rw [bound,if_neg (show n ≠ 2 by omega)]
  exact certified cert ins a ha

-- The two quantified inequalities express the outer maximum and
-- the inner minimax. The extremal instance has strict complete lists.
theorem main (n : Nat) (_hn : 1 ≤ n) :
    (∀ p, Instance n p → ∃ m c, Certificate n p m c ∧
      ∀ a, Legal n p a → gains n p m a ≤ (if n = 2 then 0 else 2*n/3)) ∧
    (∃ p, Strict n p ∧ ∀ m, Legal n p m →
      ∃ a, Legal n p a ∧ (if n = 2 then 0 else 2*n/3) ≤ gains n p m a) :=
  ⟨upper,worst n⟩

def Stable (n : Nat) (p : Score) (k : Nat) :=
  ∃ m, Legal n p m ∧ ∀ a, Legal n p a → gains n p m a < k

theorem stable {n k : Nat} {p : Score} (ins : Instance n p) (lt : 2*n/3 < k) :
    Stable n p k := by
  obtain ⟨m,c,q,b⟩ := upper p ins
  exact ⟨m,q.1,fun a ha => Nat.lt_of_le_of_lt (certified q ins a ha) lt⟩

theorem unstable {n k : Nat} (ne : n ≠ 2) (le : k ≤ 2*n/3) :
    ∃ p, Strict n p ∧ ¬ Stable n p k := by
  obtain ⟨p,h,a⟩ := worst n
  rw [bound,if_neg ne] at a
  refine ⟨p,h,?_⟩
  rintro ⟨m,hm,b⟩
  obtain ⟨r,hr,t⟩ := a m hm
  exact Nat.not_lt_of_le (Nat.le_trans le t) (b r hr)

-- For c = a/b, k is the least integer with a*n ≤ k*b.
theorem fraction {a b n k : Nat} (_ha : 0 < a) (_hb : 0 < b) (_lt : 3*a < 2*b)
    (ne : n ≠ 2) (large : 3*a*n + 2*b ≤ 2*b*n)
    (_ceil : a*n ≤ k*b) (least : ∀ i, a*n ≤ i*b → k ≤ i) :
    ∃ p, Strict n p ∧ ¬ Stable n p k := by
  apply unstable ne
  apply least
  have e := Nat.mul_le_mul_right b (show 2*n ≤ 3*(2*n/3)+2 by omega)
  rw [Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc 2] at e
  rw [Nat.mul_assoc 3,Nat.mul_assoc 2,Nat.mul_comm b n] at large
  omega

def tied : Score := fun i j => if i ≠ j ∧ i < 3 ∧ j < 3 then 1 else 0

theorem exampleTies : Instance 4 tied ∧ Achieves 4 tied := by
  have ins : Instance 4 tied := by
    refine ⟨by simp [tied],?_⟩
    intro i j _ _
    simp [tied,ne_eq,eq_comm,and_comm,and_left_comm]
  exact ⟨ins,upper _ ins⟩

theorem exampleThree : (∀ p, Instance 3 p → Achieves 3 p) ∧ Worst 3 2 :=
  main 3 (by decide)

#print axioms main
#print axioms upper
#print axioms stable
#print axioms unstable
#print axioms fraction
#print axioms exampleTies
#print axioms exampleThree
end Room

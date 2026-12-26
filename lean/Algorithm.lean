import Rounds
import Main
namespace Room

-- One partner check and one allowance summand per agent, then a table
-- of ordered edge checks. All ranks are accessed by index.
def edgeOK (p : Score) (m c : Mate) (i j : Nat) : Bool :=
  decide (0 < p i j →
    (if p i (m i) < p i j then 1 else 0) + (if p j (m j) < p j i then 1 else 0) ≤ c i + c j)

def tableOK (n : Nat) (p : Score) (m c : Mate) :=
  (List.range n).map fun i => (List.range n).map (edgeOK p m c i)

def verify (n : Nat) (p : Score) (m c : Mate) : Bool :=
  ok n p m && decide (3*sum c n ≤ 2*n) &&
    (tableOK n p m c).all (fun row => row.all id)

theorem verification (n : Nat) (p : Score) (m c : Mate) :
    verify n p m c = true ↔ Certificate n p m c := by
  simp only [verify, Bool.and_eq_true,ok_iff,decide_eq_true_eq,tableOK,List.all_eq_true,
    List.mem_map,List.mem_range,Certificate]
  constructor
  · rintro ⟨⟨a,b⟩,d⟩
    refine ⟨a,b,fun i j hi hj => ?_⟩
    exact of_decide_eq_true (d _ ⟨i,hi,rfl⟩ (edgeOK p m c i j) (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))
  rintro ⟨a,b,d⟩
  refine ⟨⟨a,b⟩,?_⟩
  rintro _ ⟨i,hi,rfl⟩ z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  exact decide_eq_true (d i j hi (List.mem_range.mp hj))

def checks (n : Nat) (p : Score) (m c : Mate) :=
  (List.range n).length + n + (tableOK n p m c).flatten.length

theorem countChecks (n : Nat) (hn : 1 ≤ n) (p : Score) (m c : Mate) :
    checks n p m c ≤ 3*n^2 := by
  have count (l : List Nat) :
      (l.map (fun i => (List.range n).map (edgeOK p m c i))).flatten.length = l.length*n := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.flatten_cons,List.length_append,ih]
      simp [Nat.succ_mul,Nat.add_comm]
  unfold checks tableOK
  rw [count,List.length_range,Nat.pow_two]
  have := Nat.mul_le_mul_left n hn
  omega

open Stars

def Output (n : Nat) (p : Score) (m c : Mate) (d k : Nat) :=
  (n ≤ 2 ∧ m = smallMate n p ∧ c = (fun _ => 0) ∧ d = 0 ∧ k = 0) ∨
  ∃ t f, Run (ranks p) (fun _ => none) t d k ∧ Picks (n:=n) t f ∧
    (∀ i j, t j = some i → p i j ≤ p i (f i)) ∧
    m = trim p (lift (partner t f)) ∧
    c = (fun i => if h : i < n then pay t f ⟨i,h⟩ else 0)

-- d counts rounds. k counts preference-list entries consumed in both scans.
theorem algorithm (n : Nat) (hn : 1 ≤ n) (p : Score) (ins : Instance n p) :
    ∃ m c d k, Output n p m c d k ∧ d ≤ n ∧ k ≤ 2*n^3 ∧
      checks n p m c ≤ 3*n^2 ∧ verify n p m c = true ∧
      Certificate n p m c ∧ ∀ a, Legal n p a → gains n p m a ≤ bound n := by
  by_cases e : n ≤ 2
  · obtain ⟨cert,z⟩ := tiny e ins
    refine ⟨_,_,0,0,.inl ⟨e,rfl,rfl,rfl,rfl⟩,Nat.zero_le _,Nat.zero_le _,
      countChecks _ hn _ _ _,(verification _ _ _ _).mpr cert,cert,?_⟩
    intro a ha; rw [z _ ha]; exact Nat.zero_le _
  obtain ⟨t,d,k,run,g,b,u,v⟩ := construction (n:=n) (ranks p)
    (by omega) (fun i => ins.1 _ i.isLt)
  obtain ⟨f,q,top⟩ := choices (ranks p) t
  have cert := extract ins g q b
  refine ⟨_,_,d,k,.inr ⟨t,f,run,q,top,rfl,rfl⟩,u,v,countChecks _ hn _ _ _,
    (verification _ _ _ _).mpr cert,cert,?_⟩
  intro a ha
  rw [bound,if_neg (show n ≠ 2 by omega)]
  exact certified cert ins a ha

theorem runExample :
    ∃ m c d k, Output 4 tied m c d k ∧ d ≤ 4 ∧ k ≤ 128 ∧
      checks 4 tied m c ≤ 48 ∧ verify 4 tied m c = true ∧
      Certificate 4 tied m c ∧ ∀ a, Legal 4 tied a → gains 4 tied m a ≤ 2 :=
  algorithm 4 (by decide) tied exampleTies.1

theorem triangleAudit : verify 3 (cycleScore 3) matched outside = true := by decide +kernel

#print axioms verification
#print axioms countChecks
#print axioms algorithm
#print axioms runExample
#print axioms triangleAudit
end Room

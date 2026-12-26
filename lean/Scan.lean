import Grow
namespace Room.Stars
noncomputable section

variable {n : Nat} {p : Rank n}
abbrev Lists (n : Nat) := V n → List (V n)
abbrev Move (n : Nat) := Plan n → V n → V n → Plan n → Prop

def initial (p : Rank n) : Lists n := fun i =>
  (List.finRange n).mergeSort (fun a b => decide (p i b ≤ p i a))
def Ordered (p : Rank n) (L : Lists n) :=
  ∀ i, (L i).Pairwise fun a b => p i b ≤ p i a

theorem sorted (p : Rank n) : Ordered p (initial p) := by
  intro i
  have a := List.sorted_mergeSort (le:=fun a b => decide (p i b ≤ p i a))
    (by intro a b c; simp; omega) (by intro a b; simp; omega) (List.finRange n)
  simpa [initial] using a

theorem present (p : Rank n) (i j : V n) : j ∈ initial p i := by
  apply List.mem_mergeSort.mpr
  exact List.mem_iff_getElem.mpr ⟨j.val,by simp,by simp [Fin.ext_iff]⟩

def pop (L : Lists n) (x : V n) : Lists n := fun i =>
  if i = x then (L x).tail else L i
def left (L : Lists n) := total fun i => (L i).length

theorem startCost (p : Rank n) : left (initial p) = n*n := by
  have rep (k : Nat) : sum (fun _ => n) k = k*n := by
    induction k with
    | zero => simp [sum]
    | succ k ih => rw [sum,ih,Nat.succ_mul]
  refine Eq.trans ?_ (rep n)
  apply same; intro i hi; simp [initial,hi]

theorem popCost {L : Lists n} {x y l} (head : L x = y::l) :
    left (pop L x) + 1 = left L := by
  have h := edit (f:=fun i => (pop L x i).length) (g:=fun i => (L i).length)
    x (by intro j ne; simp [pop,ne])
  change left (pop L x) + (L x).length = left L + (pop L x x).length at h
  rw [show pop L x x = l by simp [pop,head],head,List.length_cons] at h
  omega

-- Every transition consumes exactly one entry from the indicated list.
inductive Scan (T : Move n) : Plan n → Lists n → Plan n → Lists n → Nat → Prop
  | done (m L) : Scan T m L m L 0
  | read {m} {L : Lists n} {r F k i j l t} : L i = j::l → T m i j t →
      Scan T t (pop L i) r F k → Scan T m L r F (k+1)

theorem drive (T : Move n) (Inv : Plan n → Lists n → Prop)
    (Done : Plan n → Lists n → Prop)
    (go : ∀ m L, Inv m L → Ordered p L → Done m L ∨
      ∃ i j l t, L i = j::l ∧ T m i j t ∧ Inv t (pop L i))
    (m : Plan n) (a : Inv m (initial p)) :
    ∃ r F k, Scan T m (initial p) r F k ∧ Done r F ∧ k ≤ n*n := by
  have aux (fuel : Nat) (u : Plan n) (L : Lists n)
      (ok : Inv u L) (o : Ordered p L) (h : left L ≤ fuel) :
      ∃ r F k, Scan T u L r F k ∧ Done r F ∧ k ≤ fuel := by
    induction fuel generalizing u L with
    | _ =>
      rcases go u L ok o with z|⟨i,j,l,t,e,b,d⟩
      · exact ⟨_,_,0,.done _ _,z,Nat.zero_le _⟩
      have := popCost e
      first
      | omega
      | rename_i k ih
        have order : Ordered p (pop L i) := by
          intro x
          by_cases v : x = i
          · subst x
            rw [show pop L i i = l by simp [pop,e]]
            exact (List.pairwise_cons.mp (e ▸ o i :
              (j::l).Pairwise fun a b => p i b ≤ p i a)).2
          simpa [pop,v] using o x
        obtain ⟨r,F,len,run,stop,c⟩ := ih t _ d order (by omega)
        exact ⟨r,F,len+1,.read e b run,stop,by omega⟩
  exact aux _ _ _ a (sorted p) (Nat.le_of_eq (startCost _))

theorem skipped {L : Lists n} {x y l} (h : L x = y::l) {i j} (a : j ∉ pop L x i) :
    (i = x ∧ j = y) ∨ j ∉ L i := by
  by_cases e : i = x
  · subst i; simp [pop,h] at a; by_cases b : j = y
    · exact .inl ⟨rfl,b⟩
    exact .inr (by simp [h,a,b])
  exact .inr (by simpa [pop,e] using a)

theorem ahead {L : Lists n} {x y l} (o : Ordered p L) (h : L x = y::l)
    {j} (b : p x y < p x j) : j ∉ L x := by
  have e := o x
  rw [h] at e ⊢
  intro m
  rcases List.mem_cons.mp m with rfl|u
  · omega
  exact Nat.not_lt_of_le ((List.pairwise_cons.mp e).1 _ u) b

#print axioms drive
end
end Room.Stars

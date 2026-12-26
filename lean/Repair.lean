import State
namespace Room.Stars
noncomputable section
variable {n : Nat} {m : Plan n} {p : Rank n} {x y c : V n}

theorem rescue (g : Loose p m) (e : m x = some y) (vacant : Free m c)
    (better : p x y < p x c)
    (fav : ∀ i j, m i = some j → p i j < p i c → p c i ≤ p c x) :
    let r := put m x (some c)
    Loose p r ∧ size m ≤ size r ∧ total (position p m) < total (position p r) := by
  let r := put m x (some c)
  have neq : c ≠ y := by intro h; rw [h] at better; omega
  have back (i j) (h : r i = some j) :
      ∃ k, m i = some k ∧ p i k ≤ p i j ∧ m j = none := by
    by_cases a : i = x
    · subst i; simp [r] at h; subst j
      exact ⟨y,e,Nat.le_of_lt better,vacant.2⟩
    simp [r,a] at h
    exact ⟨j,h,Nat.le_refl _,g.top _ _ h⟩
  have keep (i) (h : m i = none) : r i = none := by
    have ne : i ≠ x := by rintro rfl; simp_all
    simp [r,ne,h]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro b
    have u := updateLoad m x (some c) b
    refine Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq u) ?_)
    by_cases h : c = b
    · subst b
      rw [loadZero vacant.1,yes rfl]; decide
    simp only [Option.some.injEq,no h,Nat.add_zero]
    exact g.cap b
  · intro i j h; exact keep j (back i j h).choose_spec.2.2
  · intro i j h b lt
    obtain ⟨k,hk,s,_⟩ := back i j h
    have a := g.safe i k hk b (by omega)
    refine ⟨keep _ a.1,?_⟩
    intro t ht
    by_cases u : t = x
    · subst t; simp [r] at ht; subst b
      exact fav i k hk (by omega)
    exact a.2 t (by simpa [r,u] using ht)
  · have L := updateLeaves m x (some c)
    rw [e] at L; simp at L
    have a : Center r c := ⟨x,by simp [r]⟩
    have b (j) : mark (Center m j) + mark (j = c) ≤ mark (Center r j) + mark (j = y) := by
      by_cases h : j = c
      · subst j; simp [a,vacant.1]
      rw [no h,Nat.add_zero]
      by_cases q : j = y
      · rw [yes q]; have := mark_le (Center m j); omega
      by_cases z : Center m j
      · obtain ⟨t,ht⟩ := z
        have ne : t ≠ x := by rintro rfl; simp_all
        have v : Center r j := ⟨t,by simp [r,ne,ht]⟩
        rw [yes v]
        have := mark_le (Center m j); omega
      simp [z]
    have u := le b
    rw [add,add] at u
    change card (Center m) + card (fun j => j = c) ≤ card (Center r) + card (fun j => j = y) at u
    rw [singleton,singleton] at u
    change size m ≤ size r
    unfold size
    change card (Leaf r) = _ at L
    omega
  have t := updatePos p m x (some c)
  have a : position p m x = p x y := by simp [position,e]
  rw [a] at t
  change _ + _ = _ + p x c at t
  omega

-- Choose a best repaired state. A vacancy wanted by any leaf would
-- let us improve the sum of the leaves' scores without shrinking the stars.
theorem repair (h : Loose p m) : ∃ r, Tight p r ∧ size m ≤ size r := by
  obtain ⟨r,⟨g,b⟩,opt⟩ := maxBound (fun r => Loose p r ∧ size m ≤ size r)
    (fun r => total (position p r)) ⟨m,h,Nat.le_refl _⟩ _ (fun r _ => posBound p r)
  refine ⟨r,⟨g,?_⟩,b⟩
  intro i j e c lt
  obtain ⟨nonec,a⟩ := g.safe _ _ e c lt
  refine ⟨?_,a⟩
  apply Classical.byContradiction
  intro empty
  obtain ⟨x,⟨y,u,v⟩,f⟩ := best (fun x => ∃ y, r x = some y ∧ p x y < p x c)
    (p c) ⟨i,j,e,lt⟩
  obtain ⟨good,len,inc⟩ := rescue g u ⟨empty,nonec⟩ v
    (fun q w hq qw => f q ⟨w,hq,qw⟩)
  exact Nat.not_lt_of_le (opt _ ⟨good,Nat.le_trans b len⟩) inc

#print axioms repair
end
end Room.Stars

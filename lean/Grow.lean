import Requests

namespace Room.Stars
noncomputable section
variable {n : Nat} {m : Plan n} {p : Rank n} {y : V n} {Q : V n → Prop}

theorem vacancy (m : Plan n) (y : V n) :
    card (Center m) ≤ card (Center (put m y none)) + mark (Alone m y) := by
  let t := put m y none
  have lost (c) (h : Center m c) (a : ¬Center t c) : m y = some c ∧ Alone m y := by
    have e := updateLoad m y none c
    rw [loadZero a] at e
    have := loadPos h
    by_cases u : m y = some c
    · rw [yes u] at e
      exact ⟨u,c,u,by omega⟩
    rw [no u] at e; omega
  by_cases h : ∃ c, Center m c ∧ ¬Center t c
  · obtain ⟨c,b,a⟩ := h
    obtain ⟨e,u⟩ := lost c b a
    rw [yes u,← singleton c]
    unfold card
    rw [← add]
    apply le
    intro i
    change mark (Center m i) ≤ mark (Center t i) + mark (i = c)
    by_cases d : Center m i
    · rw [yes d]
      by_cases v : Center t i
      · simp [v]
      have eq := Option.some.inj ((lost i d v).1.symm.trans e)
      simp [eq]
    simp [d]
  exact Nat.le_trans (card_mono (fun c e => Classical.byContradiction fun a => h ⟨c,e,a⟩))
    (Nat.le_add_right _ _)

open Classical in
def promote (m : Plan n) (y : V n) (Q : V n → Prop) : Plan n :=
  fun i => if Q i then some y else put m y none i

theorem promotion (g : Tight p m) (hy : ¬Center m y)
    (h : ∀ x, Q x → Free m x ∧ y ≠ x ∧ Guard p m x y)
    (lo : mark (Alone m y) < card Q) (hi : card Q ≤ 2) :
    Loose p (promote m y Q) ∧ size m < size (promote m y Q) := by
  classical
  let t := put m y none
  let r := promote m y Q
  have ny : ¬Q y := fun q => (h y q).2.1 rfl
  have empty (i) (a : Q i) : t i = none := by
    simp [t,Ne.symm (h _ a).2.1,(h i a).1.2]
  have back (i j) (e : r i = some j) : (Q i ∧ j = y) ∨ m i = some j := by
    by_cases q : Q i
    · exact .inl ⟨q,by simpa [r,promote,q,eq_comm] using e⟩
    by_cases u : i = y
    · simp [r,promote,q,u,ny] at e
    exact .inr (by simpa [r,promote,q,u] using e)
  have root (j) (e : Center m j) : r j = none := by
    have a : ¬Q j := fun q => (h _ q).1.1 e
    have b : j ≠ y := by rintro rfl; exact hy e
    simp [r,promote,a,b,g.root e]
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro c
      by_cases a : c = y
      · subst c
        refine Nat.le_trans (card_mono ?_) hi
        intro i e
        rcases back i y e with u|u
        · exact u.1
        exact (hy (center u)).elim
      refine Nat.le_trans (card_mono ?_) (g.cap c)
      intro i e
      exact (back i c e).resolve_left fun t => a t.2
    · intro i j e
      rcases back i j e with ⟨_,rfl⟩|v
      · simp [promote,ny]
      exact root _ (center v)
    intro i j e c b
    have safe : Guard p m i j := by
      rcases back i j e with ⟨u,rfl⟩|v
      · exact (h _ u).2.2
      exact g.guard i j v
    obtain ⟨a,w⟩ := safe c b
    refine ⟨root _ a,fun z hz => w _ ?_⟩
    exact (back z c hz).resolve_left (by rintro ⟨_,rfl⟩; exact hy a)
  have l : card (Leaf r) = card (Leaf t) + card Q := by
    unfold card
    rw [← add]
    apply congrArg total; funext i
    by_cases q : Q i
    · have e : r i = some y := by simp [r,promote,q]
      simp [Leaf,e,empty i q,q]
    have e : r i = t i := by simp [r,t,promote,q]
    simp [Leaf,e,q]
  have c : card (Center t) + 1 ≤ card (Center r) := by
    have new : Center r y := by
      apply Classical.byContradiction
      intro no
      have a (i) : ¬Q i := fun q => no ⟨i,by simp [r,promote,q]⟩
      have : card Q = 0 := by simp [card,a]
      omega
    rw [← singleton y]
    unfold card; rw [← add]
    apply le; intro i
    by_cases e : i = y
    · subst i
      have a : ¬Center t y := by
        rintro ⟨j,hj⟩
        by_cases v : j = y
        · simp [t,v] at hj
        exact hy ⟨j,by simpa [t,v] using hj⟩
      simp [a,new]
    by_cases a : Center t i
    · obtain ⟨j,hj⟩ := a
      have q : ¬Q j := fun u => leaf hj (empty j u)
      have z : Center r i := ⟨j,by simpa [r,promote,q] using hj⟩
      simp only [no e,Nat.add_zero,yes z]; exact mark_le _
    simp [a,e]
  have u : card (Leaf t) + mark (m y ≠ none) = card (Leaf m) := by
    simpa using updateLeaves m y none
  have v : card (Center m) ≤ card (Center t) + mark (Alone m y) := vacancy m y
  have := mark_le (m y ≠ none)
  change size m < size r
  unfold size; omega

theorem stars (p : Rank n) (hn : 2 ≤ n) (diag : ∀ i, p i i = 0) :
    ∃ m, Tight p m ∧ n ≤ 3*card (Center m) := by
  obtain ⟨m,g⟩ := optimal p
  refine ⟨m,g.toTight,Nat.le_of_not_lt ?_⟩
  intro small
  obtain ⟨y,Q,a,h,lo,hi⟩ := popular g hn diag small
  obtain ⟨loose,larger⟩ := promotion g.toTight a h lo hi
  obtain ⟨r,tight,large⟩ := repair loose
  exact Nat.not_lt_of_le (g.largest _ tight) (Nat.lt_of_lt_of_le larger large)

#print axioms promotion
#print axioms stars
end
end Room.Stars

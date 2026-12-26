import Repair

namespace Room.Stars
noncomputable section
variable {n : Nat} {m : Plan n} {p : Rank n} {x y c : V n}

def transpose (p : Rank n) : Rank n := fun x y => p y x
def merit (p : Rank n) (m : Plan n) := total (position (transpose p) m)

-- Exchange a free agent for a lower-ranked leaf at a center.
theorem exchange (g : Tight p m) (a : Free m x) (e : m y = some c)
    (b : p c y < p c x) (safe : Guard p m x c) :
    let r := put (put m y none) x (some c)
    Tight p r ∧ Center r = Center m ∧ size r = size m ∧ merit p m < merit p r := by
  let t := put m y none
  let r := put t x (some c)
  have xy : x ≠ y := by rintro rfl; exact leaf e a.2
  have tx : t x = none := by simp [t,xy,a.2]
  have cx : r x = some c := by simp [r]
  have back (i j) (h : r i = some j) :
      (i = x ∧ j = c) ∨ m i = some j := by
    by_cases u : i = x
    · rw [u,cx] at h; exact .inl ⟨u,(Option.some.inj h).symm⟩
    by_cases v : i = y
    · simp [r,t,u,v,Ne.symm xy] at h
    exact .inr (by simpa [r,t,u,v] using h)
  have loads (j) : load r j = load m j := by
    have v := updateLoad t x (some c) j
    have u := updateLoad m y none j
    rw [tx] at v; rw [e] at u
    change load r j + _ = _ at v
    change load t j + _ = _ at u
    omega
  have centers : Center r = Center m := by
    funext j; apply propext
    constructor
    · rintro ⟨i,hi⟩
      rcases back i j hi with ⟨_,rfl⟩|h
      · exact center e
      exact center h
    intro h
    exact Classical.byContradiction fun no =>
      Nat.not_lt_of_le (Nat.le_of_eq ((loads _).symm.trans (loadZero no))) (loadPos h)
  have root (j) (h : Center m j) : r j = none := by
    have u : j ≠ x := by rintro rfl; exact a.1 h
    have v : j ≠ y := by rintro rfl; exact g.notCenter e h
    simp [r,t,u,v,g.root h]
  have guard (i j) (h : r i = some j) : Guard p r i j := by
    have old : Guard p m i j := by
      rcases back i j h with ⟨rfl,rfl⟩|q
      · exact safe
      exact g.guard _ _ q
    intro k lt
    obtain ⟨w,u⟩ := old k lt
    refine ⟨by rw [centers]; exact w,?_⟩
    intro z hz
    rcases back z k hz with ⟨rfl,rfl⟩|q
    · have := u _ e; omega
    exact u z q
  refine ⟨⟨⟨fun j => by rw [loads]; exact g.cap j,?_,?_⟩,guard⟩,centers,?_,?_⟩
  · intro i j h; exact root _ (by rw [← centers]; exact center h)
  · intro i j h k lt
    obtain ⟨w,u⟩ := guard i j h k lt
    rw [centers] at w
    exact ⟨root _ w,u⟩
  · change size r = size m
    unfold size
    rw [centers]
    have v := updateLeaves t x (some c)
    have u := updateLeaves m y none
    rw [tx] at v; rw [e] at u
    change card (Leaf r) + _ = _ at v
    change card (Leaf t) + _ = _ at u
    simp at v u
    omega
  change merit p m < merit p r
  have v := updatePos (transpose p) t x (some c)
  have u := updatePos (transpose p) m y none
  have h1 : position (transpose p) t x = 0 := by simp [position,tx]
  have h2 : position (transpose p) m y = p c y := by simp [position,e,transpose]
  rw [h1] at v; rw [h2] at u
  change merit p r + 0 = merit p t + p c x at v
  change merit p t + p c y = merit p m + 0 at u
  omega

structure Optimal (p : Rank n) (m : Plan n) extends Tight p m where
  largest : ∀ r, Tight p r → size r ≤ size m
  favored : ∀ r, Tight p r → size r = size m → merit p r ≤ merit p m

theorem optimal (p : Rank n) : ∃ m, Optimal p m := by
  have empty : Tight p (fun _ => none) := by
    constructor
    · constructor
      · intro c; rw [loadZero (by simp [Center])]; decide
      · simp
      simp
    simp
  obtain ⟨a,h,b⟩ := maxBound (Tight p) size ⟨_,empty⟩ _ (fun r _ => capSize r)
  obtain ⟨m,⟨u,e⟩,w⟩ := maxBound (fun r => Tight p r ∧ size r = size a)
    (merit p) ⟨_,h,rfl⟩ _ (fun r _ => posBound (transpose p) r)
  exact ⟨m,u,fun r g => by rw [e]; exact b r g,fun r g t => w r ⟨g,t.trans e⟩⟩

theorem prepared (g : Optimal p m) (small : 3*card (Center m) < n)
    (hn : 2 ≤ n) (diag : ∀ i, p i i = 0) (h : Free m x) :
    ∃ y, y ≠ x ∧ ¬Center m y ∧ Guard p m x y := by
  have ex : ∃ y, y ≠ x ∧ ¬Center m y := by
    apply Classical.byContradiction
    intro no
    have e : total (n:=n) (fun _ => 1) ≤ card (Center m) + card (fun j => j = x) := by
      unfold card; rw [← add]
      apply le
      intro i
      by_cases a : i = x
      · simp [a]
      have z : Center m i := Classical.byContradiction fun b => no ⟨i,a,b⟩
      simp [z]
    rw [ones,singleton] at e; omega
  let P := fun y => y ≠ x ∧ (¬Center m y ∨ ¬Reject p m x y)
  obtain ⟨y,ne,u⟩ := ex
  obtain ⟨c,⟨d,t⟩,top⟩ := best P (p x) ⟨y,ne,.inl u⟩
  have guard : Guard p m x c := by
    intro b lt
    have nx : b ≠ x := by
      rintro rfl
      rw [diag] at lt
      exact False.elim (by omega)
    exact ⟨Classical.byContradiction fun e => Nat.not_lt_of_le (top b ⟨nx,.inl e⟩) lt,
      Classical.byContradiction fun e => Nat.not_lt_of_le (top b ⟨nx,.inr e⟩) lt⟩
  refine ⟨c,d,?_,guard⟩
  rcases t with q|q
  · exact q
  apply False.elim
  apply q
  intro i hi
  exact Nat.le_of_not_lt fun bad => by
    obtain ⟨hr,_,er,inc⟩ := exchange g.toTight h hi bad guard
    exact Nat.not_lt_of_le (g.favored _ hr er) inc

#print axioms prepared
end
end Room.Stars

import Scan
namespace Room.Stars
noncomputable section
variable {n : Nat} {m : Plan n} {p : Rank n} {L : Lists n} {x c y : V n}

def Passed (p : Rank n) (m : Plan n) (i j : V n) :=
  i = j ∨ Center m j ∧ (Reject p m i j ∨ m i = some j)

def Rejections (p : Rank n) (m : Plan n) (L : Lists n) :=
  ∀ i j, j ∉ L i → Passed p m i j

def WorstLeaf (p : Rank n) (m : Plan n) (c y : V n) :=
  m y = some c ∧ ∀ i, m i = some c → p c y ≤ p c i

inductive Apply (p : Rank n) : Move n where
  | skip {m x c} : Free m x → (x = c ∨ Center m c ∧ Reject p m x c) → Apply p m x c m
  | take {m x y c} : Free m x → WorstLeaf p m c y → p c y < p c x →
      Apply p m x c (put (put m y none) x (some c))

theorem persist (a : Free m x) (e : WorstLeaf p m c y) (b : p c y < p c x)
    (cent : Center (put (put m y none) x (some c)) = Center m) {i j}
    (h : Passed p m i j) : Passed p (put (put m y none) x (some c)) i j := by
  let r := put (put m y none) x (some c)
  have rej (z) (u : Reject p m z j) : Reject p r z j := by
    intro w hw
    by_cases v : w = x
    · subst w; simp [r] at hw; subst j
      have := u y e.1; omega
    by_cases t : w = y
    · simp [r,v,t,show y ≠ x by rintro rfl; exact leaf e.1 a.2] at hw
    exact u w (by simpa [r,t,v] using hw)
  rcases h with v|⟨v,t⟩
  · exact .inl v
  refine .inr ⟨by rw [cent]; exact v,?_⟩
  rcases t with u|u
  · exact .inl (rej i u)
  have ix : i ≠ x := by rintro rfl; exact leaf u a.2
  by_cases d : i = y
  · subst i
    have := Option.some.inj (u.symm.trans e.1)
    subst j
    exact .inl (rej y e.2)
  exact .inr (by simp [ix,d,u])

def Finished (p : Rank n) (m : Plan n) (L : Lists n) :=
  ∃ f : V n → V n, ∀ x, Free m x →
    (L x).head? = some (f x) ∧ f x ≠ x ∧ ¬Center m (f x) ∧ Guard p m x (f x)

theorem candidate (small : 3*card (Center m) < n) (hn : 2 ≤ n)
    (diag : ∀ i, p i i = 0) (h : Rejections p m L) (o : Ordered p L) (a : Free m x) :
    ∃ c l, L x = c::l ∧ Guard p m x c := by
  have nonempty : L x ≠ [] := by
    intro e
    have b (i) : 1 ≤ mark (Center m i) + mark (i = x) := by
      rcases h x i (by simp [e]) with u|u
      · simp [u]
      simp [u.1]
    have u := le b
    rw [ones,add] at u
    change n ≤ card (Center m) + card (fun i => i = x) at u
    rw [singleton] at u; omega
  cases eq : L x with
  | nil => contradiction
  | cons c l =>
    refine ⟨c,l,rfl,?_⟩
    intro j lt
    rcases h x j (ahead o eq lt) with e|⟨u,v⟩
    · subst j; rw [diag] at lt; omega
    exact ⟨u,v.resolve_right (by simp [a.2])⟩

theorem proposals (g : Tight p m) (hn : 2 ≤ n) (diag : ∀ i, p i i = 0)
    (small : 3*card (Center m) < n) :
    ∃ r F k, Scan (Apply p) m (initial p) r F k ∧
      (Tight p r ∧ size r = size m ∧ Center r = Center m ∧ Finished p r F) ∧ k ≤ n*n := by
  let inv := fun t K => Tight p t ∧ size t = size m ∧ Center t = Center m ∧ Rejections p t K
  apply drive (Apply p) inv
  · intro t K h o
    obtain ⟨good,sz,ct,re⟩ := h
    have can {x} (a : Free t x) := candidate (m:=t) (by rwa [ct]) hn diag re o a
    by_cases stop : ∀ i j l, Free t i → K i = j::l → j ≠ i ∧ ¬Center t j
    · left
      refine ⟨good,sz,ct,fun i => (K i).headD i,?_⟩
      intro i a
      obtain ⟨j,l,e,u⟩ := can a
      have b := stop i j l a e
      simp only [e,List.headD_cons,List.head?_cons]
      exact ⟨trivial,b.1,b.2,u⟩
    right
    have active : ∃ i j l, Free t i ∧ K i = j::l ∧ (i = j ∨ Center t j) := by
      apply Classical.byContradiction
      intro no
      apply stop
      intro i j l a e
      exact ⟨fun z => no ⟨i,j,l,a,e,.inl z.symm⟩,fun v => no ⟨i,j,l,a,e,.inr v⟩⟩
    obtain ⟨i,j,l,a,e,w⟩ := active
    by_cases skip : i = j ∨ Center t j ∧ Reject p t i j
    · refine ⟨i,j,l,t,e,.skip a skip,good,sz,ct,?_⟩
      intro z c hz
      rcases skipped e hz with ⟨rfl,rfl⟩|u
      · rcases skip with v|v
        · exact .inl v
        exact .inr ⟨v.1,.inl v.2⟩
      exact re z c u
    have cj := w.resolve_left fun z => skip (.inl z)
    obtain ⟨y,ey,miny⟩ := best (fun y => t y = some j)
      (fun u => total (p j) - p j u) cj
    have worst : WorstLeaf p t j y := by
      refine ⟨ey,?_⟩
      intro z v
      have := miny _ v
      have := term (p j) y
      have := term (p j) z
      omega
    have b : p j y < p j i := Nat.lt_of_not_le fun bad =>
      skip (.inr ⟨cj,fun z v => Nat.le_trans bad (worst.2 z v)⟩)
    obtain ⟨j',l',e',guard⟩ := can a
    rw [e] at e'
    obtain ⟨rfl,rfl⟩ := List.cons.inj e'
    obtain ⟨tg,cc,se,_⟩ := exchange good a ey b guard
    refine ⟨i,j,l,_,e,.take a worst b,tg,se.trans sz,cc.trans ct,?_⟩
    intro z c hz
    rcases skipped e hz with ⟨rfl,rfl⟩|u
    · exact .inr ⟨by rw [cc]; exact cj,.inr (by simp)⟩
    exact persist a worst b cc (re _ _ u)
  exact ⟨g,rfl,rfl,fun i j h => (h (present _ i j)).elim⟩

#print axioms proposals
end
end Room.Stars

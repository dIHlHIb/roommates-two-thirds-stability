import Proposals
namespace Room.Stars
noncomputable section
variable {n : Nat} {m : Plan n} {p : Rank n}

def Wants (p : Rank n) (m : Plan n) (i c : V n) :=
  ∃ j, m i = some j ∧ p i j < p i c

inductive Fill (p : Rank n) : Move n where
  | skip {m c i} : Free m c → ¬Wants p m i c → Fill p m c i m
  | take {m c i} : Free m c → Wants p m i c → Fill p m c i (put m i (some c))

def Over (m : Plan n) (L : Lists n) := ∀ c, Free m c → L c = []

theorem holes (g : Loose p m) :
    ∃ r F k, Scan (Fill p) m (initial p) r F k ∧
      (Tight p r ∧ size m ≤ size r ∧ Over r F) ∧ k ≤ n*n := by
  let inv := fun t (K : Lists n) => Loose p t ∧ size m ≤ size t ∧
    ∀ c i, i ∉ K c → ¬Wants p t i c
  apply drive (Fill p) inv
  · intro t K h o
    obtain ⟨good,sz,passed⟩ := h
    by_cases a : ∃ c i l, Free t c ∧ K c = i::l
    · right
      obtain ⟨c,i,l,vac,e⟩ := a
      by_cases w : Wants p t i c
      · obtain ⟨j,eq,b⟩ := w
        have fav (x y) (u : t x = some y) (v : p x y < p x c) : p c x ≤ p c i :=
          Nat.le_of_not_lt fun lt => passed c x (ahead o e lt) ⟨y,u,v⟩
        obtain ⟨tg,inc,_⟩ := rescue good eq vac b fav
        refine ⟨c,i,l,_,e,.take vac ⟨j,eq,b⟩,tg,Nat.le_trans sz inc,?_⟩
        rintro d x mbr ⟨y,txy,lt⟩
        rcases skipped e mbr with ⟨rfl,rfl⟩|miss
        · rw [putSelf] at txy; have := Option.some.inj txy; subst y; omega
        apply passed d x miss
        by_cases same : x = i
        · subst x; rw [putSelf] at txy
          have := Option.some.inj txy; subst y
          exact ⟨j,eq,by omega⟩
        exact ⟨y,by simpa [same] using txy,lt⟩
      refine ⟨c,i,l,t,e,.skip vac w,good,sz,?_⟩
      intro d x mbr
      rcases skipped e mbr with ⟨rfl,rfl⟩|miss
      · exact w
      exact passed _ _ miss
    have stop : Over t K := by
      intro c hc
      cases e : K c with
      | nil => rfl
      | cons i l => exact (a ⟨c,i,l,hc,e⟩).elim
    left
    refine ⟨⟨good,?_⟩,sz,stop⟩
    intro i j u c lt
    obtain ⟨empty,reject⟩ := good.safe i j u c lt
    refine ⟨Classical.byContradiction (fun ne => ?_),reject⟩
    exact passed c i (by rw [stop c ⟨ne,empty⟩]; simp) ⟨j,u,lt⟩
  exact ⟨g,Nat.le_refl _,fun c i h => (h (present _ c i)).elim⟩

-- Only list heads and local star data are needed to select the new center.
def Fans (m : Plan n) (L : Lists n) (y : V n) (Q : V n → Prop) :=
  (∀ i, Free m i → ∃ j, (L i).head? = some j ∧ j ≠ i ∧ ¬Center m j) ∧
  (∀ i, Q i → Free m i ∧ (L i).head? = some y) ∧
  mark (Alone m y) < card Q ∧ card Q ≤ 2

inductive Round (p : Rank n) : Plan n → Plan n → Nat → Prop where
  | turn {m t r L F y Q k j} :
      3 * card (Center m) < n →
      Scan (Apply p) m (initial p) t L k →
      Fans t L y Q →
      Scan (Fill p) (promote t y Q) (initial p) r F j →
      Over r F → Round p m r (k+j)

theorem grow (g : Tight p m) (hn : 2 ≤ n) (diag : ∀ i, p i i = 0)
    (small : 3*card (Center m) < n) :
    ∃ r k, Round p m r k ∧ Tight p r ∧ size m < size r ∧ k ≤ 2*(n*n) := by
  obtain ⟨t,L,k,run,⟨good,sz,ct,f,ok⟩,cost⟩ := proposals g hn diag small
  obtain ⟨y,Q,a,h,b,c,u⟩ := selectFans good (by rwa [ct]) f (fun i e => (ok i e).2)
  have fans : Fans t L y Q := by
    refine ⟨fun i fr => ⟨f i,(ok i fr).1,(ok i fr).2.1,(ok i fr).2.2.1⟩,?_,b,c⟩
    intro i q
    exact ⟨(h _ q).1,by rw [← u i q]; exact (ok i (h _ q).1).1⟩
  obtain ⟨loose,inc⟩ := promotion good a h b c
  obtain ⟨r,F,j,run',⟨g',ge,over⟩,cost'⟩ := holes loose
  exact ⟨r,k+j,.turn small run fans run' over,g',by omega,by omega⟩

inductive Run (p : Rank n) : Plan n → Plan n → Nat → Nat → Prop where
  | stop {m} : n ≤ 3 * card (Center m) → Run p m m 0 0
  | step {m r s k j d} : Round p m r k → Run p r s d j → Run p m s (d+1) (k+j)

theorem sizeBound (g : Tight p m) : size m ≤ n := by
  have e := requests g.toLoose id
  unfold size; omega

theorem construction (p : Rank n) (hn : 2 ≤ n) (diag : ∀ i, p i i = 0) :
    ∃ r d k, Run p (fun _ => none) r d k ∧ Tight p r ∧ n ≤ 3*card (Center r) ∧
      d ≤ n ∧ k ≤ 2*n^3 := by
  have aux (fuel : Nat) (m : Plan n) (g : Tight p m) (h : n ≤ size m + fuel) :
      ∃ r d k, Run p m r d k ∧ Tight p r ∧ n ≤ 3*card (Center r) ∧
        d ≤ fuel ∧ k ≤ fuel*(2*(n*n)) := by
    induction fuel generalizing m with
    | _ =>
      by_cases done : n ≤ 3*card (Center m)
      · exact ⟨_,_,_,.stop done,g,done,Nat.zero_le _,Nat.zero_le _⟩
      obtain ⟨t,j,mv,v,more,c⟩ := grow g hn diag (Nat.lt_of_not_le done)
      have := sizeBound v
      first
      | omega
      | rename_i f ih
        obtain ⟨r,d,k,run,u,e,b,z⟩ := ih _ v (by omega)
        exact ⟨_,_,_,.step mv run,u,e,by omega,by rw [Nat.succ_mul]; omega⟩
  have empty : Tight p (fun _ => none) := by
    constructor
    · constructor
      · intro c; rw [loadZero (by simp [Center])]; decide
      · simp
      simp
    simp
  simpa only [show n * (2 * (n*n)) = 2*n^3 by
    simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]] using
    aux n _ empty (by omega)

#print axioms grow
#print axioms construction
end
end Room.Stars

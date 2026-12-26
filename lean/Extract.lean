import Grow
import Complete

namespace Room.Stars
noncomputable section

variable {n : Nat} {m : Plan n} {p : Rank n} {f : V n → V n}
def Picks (m : Plan n) (f : V n → V n) := ∀ c, Center m c → m (f c) = some c

def Kept (m : Plan n) (f : V n → V n) (i : V n) := ∃ c, m i = some c ∧ f c = i

theorem choices (p : Rank n) (m : Plan n) :
    ∃ f, Picks m f ∧ ∀ c i, m i = some c → p c i ≤ p c (f c) := by
  classical
  have ex (c) : ∃ a, (Center m c → m a = some c) ∧ ∀ i, m i = some c → p c i ≤ p c a := by
    by_cases e : Center m c
    · obtain ⟨x,h,u⟩ := best (fun i => m i = some c) (p c) e
      exact ⟨x,fun _ => h,u⟩
    exact ⟨c,fun h => (e h).elim,fun i h => (e (center h)).elim⟩
  exact ⟨fun c => Classical.choose (ex c),fun c => (Classical.choose_spec (ex c)).1,
    fun c => (Classical.choose_spec (ex c)).2⟩

theorem countKept (q : Picks m f) : card (Kept m f) = card (Center m) := by
  let a := fun i c => mark (m i = some c ∧ f c = i)
  have row (i) : total (a i) = mark (Kept m f i) := by
    cases e : m i with
    | none => simp [a,Kept,e]
    | some b =>
      by_cases h : f b = i
      · have u : a i = fun c => mark (c = b) := by
          funext c
          by_cases v : c = b
          · simp [a,e,v,h]
          simp [a,e,v,Ne.symm v]
        rw [u]; exact (singleton b).trans (yes ⟨b,e,h⟩).symm
      have u : a i = fun _ => 0 := by
        funext c
        by_cases v : c = b
        · simp [a,e,v,h]
        simp [a,e,Ne.symm v]
      rw [u,zero]; simp [Kept,e,h]
  have col (c) : total (fun i => a i c) = mark (Center m c) := by
    by_cases h : Center m c
    · have u : (fun i => a i c) = fun i => mark (i = f c) := by
        funext i
        by_cases e : i = f c
        · simp [e,a,q c h]
        simp [a,e,Ne.symm e]
      rw [u]; exact (singleton _).trans (yes h).symm
    have none (i) : m i ≠ some c := fun e => h (center e)
    simp [a,none,h]
  exact (congrArg total (funext row)).symm.trans ((cross a).trans (congrArg total (funext col)))

open Classical in
def partner (m : Plan n) (f : V n → V n) (i : V n) :=
  if Center m i then f i else if Kept m f i then (m i).getD i else i

theorem matchedLeaf (g : Tight p m) (_q : Picks m f) {i} (h : Kept m f i) :
    ∃ c, m i = some c ∧ partner m f i = c ∧ partner m f c = i := by
  obtain ⟨c,e,u⟩ := h
  have k : Kept m f i := ⟨c,e,u⟩
  exact ⟨c,e,by simp [partner,g.notCenter e,k,e],by simp [partner,center e,u]⟩

theorem involution (g : Tight p m) (q : Picks m f) (i : V n) :
    partner m f (partner m f i) = i := by
  by_cases a : Center m i
  · have h : Kept m f (f i) := ⟨i,q i a,rfl⟩
    have z : partner m f i = f i := by simp [partner,a]
    rw [z]
    simp [partner,h,g.notCenter (q i a),q i a]
  by_cases b : Kept m f i
  · obtain ⟨_,_,e,u⟩ := matchedLeaf g q b; rw [e,u]
  simp [partner,a,b]

def pay (m : Plan n) (f : V n → V n) (i : V n) := mark (¬Kept m f i)

theorem totalPay (q : Picks m f) : total (pay m f) + card (Center m) = n := by
  rw [← countKept q]
  unfold card; rw [← add]
  refine Eq.trans (congrArg total ?_) ones
  funext i
  by_cases e : Kept m f i <;> simp [pay,e]

def val (p : Rank n) (m : Plan n) (f : V n → V n) (i j : V n) :=
  if p i (partner m f i) < p i j then 1 else 0

theorem guardVote (g : Tight p m) (q : Picks m f) {i j}
    (a : Kept m f i) (b : p i (partner m f i) < p i j) :
    pay m f j = 1 ∧ val p m f j i = 0 := by
  obtain ⟨c,e,u,_⟩ := matchedLeaf g q a
  rw [u] at b
  obtain ⟨t,v⟩ := g.guard _ _ e _ b
  have none : ¬Kept m f j := by
    rintro ⟨d,hd,_⟩
    exact leaf hd (g.root t)
  have w := v _ (q j t)
  simp [pay,none,val,partner,t,Nat.not_lt_of_le w]

theorem edge (g : Tight p m) (q : Picks m f) (i j) :
    val p m f i j + val p m f j i ≤ pay m f i + pay m f j := by
  have fallback (x y) : val p m f x y ≤ pay m f x ∨
      (pay m f y = 1 ∧ val p m f y x = 0) := by
    by_cases a : Kept m f x
    · by_cases b : p x (partner m f x) < p x y
      · exact .inr (guardVote g q a b)
      exact .inl (by simp [val,b])
    exact .inl (by simp [pay,a,val]; split <;> decide)
  have lim (x y) : val p m f x y ≤ 1 := by unfold val; split <;> decide
  have := fallback i j
  have := fallback j i
  have := lim i j
  have := lim j i
  omega

def ranks (p : Score) : Rank n := fun i j => p i.val j.val
def lift (f : V n → V n) : Mate := fun i => if h : i < n then (f ⟨i,h⟩).val else i

theorem extract {s : Score} (ins : Instance n s) (g : Tight (ranks s) m)
    (q : Picks m f) (b : n ≤ 3*card (Center m)) :
    Certificate n s (trim s (lift (partner m f)))
      (fun i => if h : i < n then pay m f ⟨i,h⟩ else 0) := by
  let a := lift (partner m f)
  have ha : Match n a := by
    intro i hi
    let x : V n := ⟨i,hi⟩
    have e : a i = (partner m f x).val := dif_pos hi
    rw [e]
    exact ⟨(partner m f x).isLt,by simp [a,lift,involution g q,x]⟩
  refine ⟨trimmed ins ha,?_,?_⟩
  · change 3*total (pay m f) ≤ 2*n
    have := totalPay q; omega
  intro i j hi hj _
  rw [unchanged ins a hi,unchanged ins a hj]
  have e := edge g q ⟨i,hi⟩ ⟨j,hj⟩
  simpa only [a,lift,dif_pos hi,dif_pos hj,val,ranks] using e

#print axioms extract
end
end Room.Stars

import Prepare

namespace Room.Stars
noncomputable section
variable {n : Nat} {m : Plan n} {p : Rank n}

def Alone (m : Plan n) (y : V n) := ∃ c, m y = some c ∧ load m c = 1

theorem countAlone (g : Loose p m) :
    card (Alone m) + card (Leaf m) ≤ 2 * card (Center m) := by
  let f := fun (c y : V n) => mark (m y = some c ∧ load m c = 1)
  have col (y) : total (fun c => f c y) = mark (Alone m y) := by
    cases e : m y with
    | none => simp [f,Alone,e]
    | some b =>
      by_cases h : load m b = 1
      · have u : (fun c => f c y) = fun c => mark (c = b) := by
          funext c
          by_cases a : c = b
          · simp [f,e,a,h]
          simp [f,e,Ne.symm a,a]
        rw [u]
        exact (singleton b).trans (yes ⟨b,e,h⟩).symm
      have u : (fun c => f c y) = fun _ => 0 := by
        funext c
        by_cases a : c = b
        · simp [f,e,a,h]
        simp [f,e,Ne.symm a]
      rw [u,zero]
      simp [Alone,e,h]
  have all : total (fun c => total (f c)) = card (Alone m) := by
    rw [cross]
    exact congrArg total (funext col)
  rw [← all,← loadTotal,Nat.two_mul]
  unfold card
  rw [← add,← add]
  apply le
  intro c
  change total (f c) + load m c ≤ mark (Center m c) + mark (Center m c)
  by_cases h : load m c = 1
  · have e : Center m c := Classical.byContradiction fun no => by
      have := loadZero no; omega
    have eq : total (f c) = load m c := by simp only [f,h,and_true]; exact h
    rw [eq,h,yes e]; decide
  have u : total (f c) = 0 := by simp [f,h]
  rw [u]
  by_cases a : Center m c
  · rw [yes a]; have := g.cap c; omega
  rw [loadZero a]; omega

def ask (m : Plan n) (f : V n → V n) (y x : V n) := Free m x ∧ f x = y

theorem requests (g : Loose p m) (f : V n → V n) :
    total (fun y => card (ask m f y)) + (card (Center m) + card (Leaf m)) = n := by
  have a : total (fun y => card (ask m f y)) = card (Free m) := by
    unfold card
    rw [cross (fun y x => mark (ask m f y x))]
    apply congrArg total; funext x
    by_cases h : Free m x
    · simp only [ask,h,true_and,yes h]
      have u : (fun y => mark (f x = y)) = fun y => mark (y = f x) := by
        funext y; simp [eq_comm]
      rw [u]; exact (singleton _).trans (yes trivial).symm
    simp [ask,h]
  rw [a]
  unfold card
  rw [← add,← add]
  refine Eq.trans (congrArg total ?_) ones
  funext i
  by_cases h : Center m i
  · simp [h,Free,Leaf,g.root h]
  by_cases e : m i = none <;> simp [Free,Leaf,h,e]

theorem pick {P : V n → Prop} {a : Nat} (b : a ≤ 1) (h : a < card P) :
    ∃ Q : V n → Prop, (∀ x, Q x → P x) ∧ a < card Q ∧ card Q ≤ 2 := by
  have ex : ∃ x, P x := by
    apply Classical.byContradiction
    intro no
    have e (x) : ¬P x := fun t => no ⟨x,t⟩
    have : card P = 0 := by simp [card,e]
    omega
  obtain ⟨x,hx⟩ := ex
  by_cases u : a = 0
  · exact ⟨fun i => i = x,by rintro i rfl; exact hx,by rw [singleton]; omega,by rw [singleton]; decide⟩
  have ex : ∃ y, P y ∧ y ≠ x := by
    apply Classical.byContradiction
    intro no
    have e := card_mono (P:=P) (Q:=fun i => i = x) fun i hi =>
      Classical.byContradiction fun ne => no ⟨i,hi,ne⟩
    rw [singleton] at e
    omega
  obtain ⟨y,hy,ne⟩ := ex
  let Q := fun i => i = x ∨ i = y
  have e : card Q = card (fun i => i = x) + card (fun i => i = y) := by
    unfold card
    rw [← add]
    apply congrArg total
    funext i
    by_cases v : i = x
    · simp [Q,v,Ne.symm ne]
    simp [Q,v]
  rw [singleton,singleton] at e
  refine ⟨Q,?_,by omega,by omega⟩
  rintro i (rfl|rfl) <;> assumption

theorem selectFans (g : Tight p m) (small : 3*card (Center m) < n)
    (f : V n → V n) (ok : ∀ x, Free m x → f x ≠ x ∧ ¬Center m (f x) ∧ Guard p m x (f x)) :
    ∃ (y : V n) (Q : V n → Prop), ¬Center m y ∧
      (∀ x, Q x → Free m x ∧ y ≠ x ∧ Guard p m x y) ∧
      mark (Alone m y) < card Q ∧ card Q ≤ 2 ∧ ∀ x, Q x → f x = y := by
  have winner : ∃ y, mark (Alone m y) < card (ask m f y) := by
    apply Classical.byContradiction
    intro no
    have b : total (fun y => card (ask m f y)) ≤ card (Alone m) :=
      le (fun y => Nat.le_of_not_lt (fun h => no ⟨y,h⟩))
    have := countAlone g.toLoose
    have := requests g.toLoose f
    omega
  obtain ⟨y,win⟩ := winner
  obtain ⟨Q,h,b,c⟩ := pick (mark_le _) win
  have a (x) (hx : Q x) : Free m x ∧ y ≠ x ∧ ¬Center m y ∧ Guard p m x y := by
    obtain ⟨fr,e⟩ := h _ hx
    rw [← e]
    exact ⟨fr,ok x fr⟩
  refine ⟨y,Q,?_,fun x hx => ⟨(a x hx).1,(a x hx).2.1,(a x hx).2.2.2⟩,b,c,fun x q => (h x q).2⟩
  intro z
  have none (x) : ¬Q x := fun e => (a x e).2.2.1 z
  have : card Q = 0 := by simp [card,none]
  omega

theorem popular (g : Optimal p m) (hn : 2 ≤ n) (diag : ∀ i, p i i = 0)
    (small : 3*card (Center m) < n) :
    ∃ (y : V n) (Q : V n → Prop), ¬Center m y ∧
      (∀ x, Q x → Free m x ∧ y ≠ x ∧ Guard p m x y) ∧
      mark (Alone m y) < card Q ∧ card Q ≤ 2 := by
  classical
  have ex (x) : ∃ y, Free m x → y ≠ x ∧ ¬Center m y ∧ Guard p m x y := by
    by_cases h : Free m x
    · obtain ⟨y,a⟩ := prepared g small hn diag h
      exact ⟨y,fun _ => a⟩
    exact ⟨x,fun t => (h t).elim⟩
  let f := fun x => Classical.choose (ex x)
  have ok (x) := Classical.choose_spec (ex x)
  obtain ⟨y,Q,v,w,b,c,_⟩ := selectFans g.toTight small f ok
  exact ⟨y,Q,v,w,b,c⟩

#print axioms popular
end
end Room.Stars

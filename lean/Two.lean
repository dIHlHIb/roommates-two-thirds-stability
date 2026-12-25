import Room
namespace Room
theorem two (p : Score) (h : Instance 2 p) :
    ∃ m, Legal 2 p m ∧ ∀ a, Legal 2 p a → gains 2 p m a = 0 := by
  let m := fun i => if p 0 1 = 0 then i else 1-i
  have h0 := h.1 0 (by decide)
  have h1 := h.1 1 (by decide)
  have e := h.2 0 1 (by decide) (by decide)
  refine ⟨m,⟨?_,?_⟩,?_⟩
  · intro i hi; unfold m; split <;> omega
  · intro i hi; unfold m
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> split <;> simp <;> omega
  intro a ha
  have b (i : Nat) (hi : i < 2) : vote p m a i = 0 := by
    have := (ha.1 i hi).1
    unfold vote
    apply if_neg
    have u : a i = 0 ∨ a i = 1 := by omega
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      rcases u with g|g
    all_goals first | omega | (rw [g]; unfold m; split <;> simp <;> omega)
  simp only [gains,sum,b 0 (by decide),b 1 (by decide), Nat.zero_add]
#print axioms two
end Room

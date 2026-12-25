import Lower
namespace Room

-- The certificate condition can hold: the triangle with 0 and 1 matched.
-- Agent 0 has its first choice and is the protected one.
def matched : Mate := fun i => if i = 0 then 1 else if i = 1 then 0 else i
def outside : Nat → Nat := fun i => if i = 0 then 0 else 1

theorem triangleCertificate : Certificate 3 (cycleScore 3) matched outside := by
  refine ⟨⟨?_,?_⟩,by decide,?_⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> decide
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> decide
  · intro i j hi hj
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;> decide

-- For three agents both bounds are therefore attained.
theorem three : Forces 3 2 ∧ ∀ a, Legal 3 (cycleScore 3) a →
    gains 3 (cycleScore 3) matched a ≤ 2 := by
  refine ⟨triangle,fun a ha => certified triangleCertificate ⟨?_,?_⟩ a ha⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> decide
  · intro i j hi hj
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;> decide
end Room

-- Reports for the remaining results.
#print axioms Room.triangleCertificate
#print axioms Room.three

import Lower
import Two

namespace Room
variable {n : Nat} {p : Score}

-- Each strict comparison between acceptable scores survives completion.
def complete (n : Nat) (p : Score) : Score := fun i j =>
  if j = i then 0 else p i j * n + j + 1

def Strict (n : Nat) (q : Score) :=
  Instance n q ∧ (∀ i j, i < n → j < n → i ≠ j → 0 < q i j) ∧
    ∀ i j k, i < n → j < n → k < n → q i j = q i k → j = k

theorem preserves (h : Instance n p) {i j k} (hi : i < n) (hj : j < n) (_hk : k < n)
    (lt : p i j < p i k) : complete n p i j < complete n p i k := by
  have ne : k ≠ i := by rintro rfl; rw [h.1 _ hi] at lt; omega
  have b := Nat.mul_le_mul_right n lt
  rw [Nat.succ_mul] at b
  unfold complete; rw [if_neg ne]; split <;> omega

theorem strict (h : Instance n p) : Strict n (complete n p) := by
  have pos (i j) (ne : i ≠ j) : 0 < complete n p i j := by simp [complete,Ne.symm ne]
  refine ⟨⟨by simp [complete],?_⟩,fun i j _ _ => pos i j,?_⟩
  · intro i j _ _
    by_cases e : i = j
    · rw [e]
    exact iff_of_true (pos i j e) (pos j i (Ne.symm e))
  intro i j k hi hj hk eq
  have e : p i j = p i k := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_lt fun a => (Nat.ne_of_lt (preserves h hi hk hj a)) eq.symm
    exact Nat.le_of_not_lt fun a => (Nat.ne_of_lt (preserves h hi hj hk a)) eq
  unfold complete at eq
  rw [e] at eq
  split at eq <;> split at eq <;> omega

def trim (p : Score) (m : Mate) : Mate := fun i => if 0 < p i (m i) then m i else i

theorem trimmed (h : Instance n p) {m} (hm : Match n m) : Legal n p (trim p m) := by
  constructor
  · intro i hi
    obtain ⟨u,v⟩ := hm i hi
    by_cases a : 0 < p i (m i)
    · have e := (h.2 i _ hi u).mp a
      simp [trim,a,v,e,u]
    simp [trim,a,hi]
  intro i hi
  unfold trim; split <;> simp_all

theorem unchanged (h : Instance n p) (m : Mate) {i} (hi : i < n) :
    p i (trim p m i) = p i (m i) := by
  unfold trim; split
  · rfl
  rw [h.1 _ hi]; omega

def Worst (n k : Nat) := ∃ q, Strict n q ∧ ∀ m, Legal n q m →
  ∃ a, Legal n q a ∧ k ≤ gains n q m a

theorem completion {k} (h : Forces n k) : Worst n k := by
  obtain ⟨p,hp,f⟩ := h
  refine ⟨_,strict hp,fun m hm => ?_⟩
  obtain ⟨a,ha,b⟩ := f _ (trimmed hp hm.1)
  refine ⟨a,⟨ha.1,fun i hi => ?_⟩,Nat.le_trans b (mono ?_)⟩
  · by_cases e : a i = i
    · exact .inl e
    exact .inr ((strict hp).2.1 i _ hi (ha.1 i hi).1 (Ne.symm e))
  intro i hi
  unfold vote; rw [unchanged hp m hi]
  split
  next lt => rw [if_pos (preserves hp hi (hm.1 i hi).1 (ha.1 i hi).1 lt)]; decide
  exact Nat.zero_le _

def bound (n : Nat) := if n = 2 then 0 else 2*n/3

theorem worst (n : Nat) : Worst n (bound n) := by
  apply completion
  by_cases e : n = 2
  · subst n
    exact ⟨fun _ _ => 0,⟨by simp,by simp⟩,fun m hm => ⟨m,hm,Nat.zero_le _⟩⟩
  simpa [bound,e] using sharp n e

theorem exampleFive : Worst 5 3 := worst 5

#print axioms trimmed
#print axioms worst
#print axioms exampleFive
end Room

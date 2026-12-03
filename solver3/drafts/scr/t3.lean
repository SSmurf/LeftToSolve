import OMAStatements.S_mo_124475
import Mathlib

namespace OMA.S_mo_124475.Proof

/-- All lists of length `m` with entries below `n`. -/
def allLists (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => (allLists n m).flatMap fun l => (List.range n).map fun x => x :: l

lemma mem_allLists (n : ℕ) : ∀ (m : ℕ) (a : List ℕ), a.length = m → (∀ x ∈ a, x < n) →
    a ∈ allLists n m
  | 0, a, hl, _ => by
    rw [List.length_eq_zero_iff.1 hl]
    simp [allLists]
  | m + 1, a, hl, h => by
    cases a with
    | nil => simp at hl
    | cons x l =>
      simp only [allLists, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨l, mem_allLists n m l (by simpa using hl) (fun y hy => h y (by simp [hy])), x,
        h x (by simp), rfl⟩

lemma c6_0_0 : ∀ l ∈ allLists 6 4, reform 6 (0 :: 0 :: l) = classical 6 (0 :: 0 :: l) := by
  decide +kernel

lemma c6_0_1 : ∀ l ∈ allLists 6 4, reform 6 (0 :: 1 :: l) = classical 6 (0 :: 1 :: l) := by
  decide +kernel

lemma c6_0_2 : ∀ l ∈ allLists 6 4, reform 6 (0 :: 2 :: l) = classical 6 (0 :: 2 :: l) := by
  decide +kernel

lemma c6_0_3 : ∀ l ∈ allLists 6 4, reform 6 (0 :: 3 :: l) = classical 6 (0 :: 3 :: l) := by
  decide +kernel

end OMA.S_mo_124475.Proof

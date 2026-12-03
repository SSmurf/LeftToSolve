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

lemma c0 : ∀ a ∈ allLists 0 0, reform 0 a = classical 0 a := by decide +kernel

lemma c1 : ∀ a ∈ allLists 1 1, reform 1 a = classical 1 a := by decide +kernel

lemma c2 : ∀ a ∈ allLists 2 2, reform 2 a = classical 2 a := by decide +kernel

lemma c3 : ∀ a ∈ allLists 3 3, reform 3 a = classical 3 a := by decide +kernel

lemma c4 : ∀ a ∈ allLists 4 4, reform 4 a = classical 4 a := by decide +kernel

lemma c5 : ∀ a ∈ allLists 5 5, reform 5 a = classical 5 a := by decide +kernel

end OMA.S_mo_124475.Proof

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

lemma c6_0_0 : ∀ l ∈ allLists 6 4, reform 6 (0 :: 0 :: l) = classical 6 (0 :: 0 :: l) := by
  decide +kernel

lemma c6_0_1 : ∀ l ∈ allLists 6 4, reform 6 (0 :: 1 :: l) = classical 6 (0 :: 1 :: l) := by
  decide +kernel

lemma c6_0_2 : ∀ l ∈ allLists 6 4, reform 6 (0 :: 2 :: l) = classical 6 (0 :: 2 :: l) := by
  decide +kernel

lemma c6_0_3 : ∀ l ∈ allLists 6 4, reform 6 (0 :: 3 :: l) = classical 6 (0 :: 3 :: l) := by
  decide +kernel

lemma c6_0_4 : ∀ l ∈ allLists 6 4, reform 6 (0 :: 4 :: l) = classical 6 (0 :: 4 :: l) := by
  decide +kernel

lemma c6_0_5 : ∀ l ∈ allLists 6 4, reform 6 (0 :: 5 :: l) = classical 6 (0 :: 5 :: l) := by
  decide +kernel

lemma c6_1_0 : ∀ l ∈ allLists 6 4, reform 6 (1 :: 0 :: l) = classical 6 (1 :: 0 :: l) := by
  decide +kernel

lemma c6_1_1 : ∀ l ∈ allLists 6 4, reform 6 (1 :: 1 :: l) = classical 6 (1 :: 1 :: l) := by
  decide +kernel

lemma c6_1_2 : ∀ l ∈ allLists 6 4, reform 6 (1 :: 2 :: l) = classical 6 (1 :: 2 :: l) := by
  decide +kernel

lemma c6_1_3 : ∀ l ∈ allLists 6 4, reform 6 (1 :: 3 :: l) = classical 6 (1 :: 3 :: l) := by
  decide +kernel

lemma c6_1_4 : ∀ l ∈ allLists 6 4, reform 6 (1 :: 4 :: l) = classical 6 (1 :: 4 :: l) := by
  decide +kernel

lemma c6_1_5 : ∀ l ∈ allLists 6 4, reform 6 (1 :: 5 :: l) = classical 6 (1 :: 5 :: l) := by
  decide +kernel

lemma c6_2_0 : ∀ l ∈ allLists 6 4, reform 6 (2 :: 0 :: l) = classical 6 (2 :: 0 :: l) := by
  decide +kernel

lemma c6_2_1 : ∀ l ∈ allLists 6 4, reform 6 (2 :: 1 :: l) = classical 6 (2 :: 1 :: l) := by
  decide +kernel

lemma c6_2_2 : ∀ l ∈ allLists 6 4, reform 6 (2 :: 2 :: l) = classical 6 (2 :: 2 :: l) := by
  decide +kernel

lemma c6_2_3 : ∀ l ∈ allLists 6 4, reform 6 (2 :: 3 :: l) = classical 6 (2 :: 3 :: l) := by
  decide +kernel

lemma c6_2_4 : ∀ l ∈ allLists 6 4, reform 6 (2 :: 4 :: l) = classical 6 (2 :: 4 :: l) := by
  decide +kernel

lemma c6_2_5 : ∀ l ∈ allLists 6 4, reform 6 (2 :: 5 :: l) = classical 6 (2 :: 5 :: l) := by
  decide +kernel

lemma c6_3_0 : ∀ l ∈ allLists 6 4, reform 6 (3 :: 0 :: l) = classical 6 (3 :: 0 :: l) := by
  decide +kernel

lemma c6_3_1 : ∀ l ∈ allLists 6 4, reform 6 (3 :: 1 :: l) = classical 6 (3 :: 1 :: l) := by
  decide +kernel

lemma c6_3_2 : ∀ l ∈ allLists 6 4, reform 6 (3 :: 2 :: l) = classical 6 (3 :: 2 :: l) := by
  decide +kernel

lemma c6_3_3 : ∀ l ∈ allLists 6 4, reform 6 (3 :: 3 :: l) = classical 6 (3 :: 3 :: l) := by
  decide +kernel

lemma c6_3_4 : ∀ l ∈ allLists 6 4, reform 6 (3 :: 4 :: l) = classical 6 (3 :: 4 :: l) := by
  decide +kernel

lemma c6_3_5 : ∀ l ∈ allLists 6 4, reform 6 (3 :: 5 :: l) = classical 6 (3 :: 5 :: l) := by
  decide +kernel

lemma c6_4_0 : ∀ l ∈ allLists 6 4, reform 6 (4 :: 0 :: l) = classical 6 (4 :: 0 :: l) := by
  decide +kernel

lemma c6_4_1 : ∀ l ∈ allLists 6 4, reform 6 (4 :: 1 :: l) = classical 6 (4 :: 1 :: l) := by
  decide +kernel

lemma c6_4_2 : ∀ l ∈ allLists 6 4, reform 6 (4 :: 2 :: l) = classical 6 (4 :: 2 :: l) := by
  decide +kernel

lemma c6_4_3 : ∀ l ∈ allLists 6 4, reform 6 (4 :: 3 :: l) = classical 6 (4 :: 3 :: l) := by
  decide +kernel

lemma c6_4_4 : ∀ l ∈ allLists 6 4, reform 6 (4 :: 4 :: l) = classical 6 (4 :: 4 :: l) := by
  decide +kernel

lemma c6_4_5 : ∀ l ∈ allLists 6 4, reform 6 (4 :: 5 :: l) = classical 6 (4 :: 5 :: l) := by
  decide +kernel

lemma c6_5_0 : ∀ l ∈ allLists 6 4, reform 6 (5 :: 0 :: l) = classical 6 (5 :: 0 :: l) := by
  decide +kernel

lemma c6_5_1 : ∀ l ∈ allLists 6 4, reform 6 (5 :: 1 :: l) = classical 6 (5 :: 1 :: l) := by
  decide +kernel

lemma c6_5_2 : ∀ l ∈ allLists 6 4, reform 6 (5 :: 2 :: l) = classical 6 (5 :: 2 :: l) := by
  decide +kernel

lemma c6_5_3 : ∀ l ∈ allLists 6 4, reform 6 (5 :: 3 :: l) = classical 6 (5 :: 3 :: l) := by
  decide +kernel

lemma c6_5_4 : ∀ l ∈ allLists 6 4, reform 6 (5 :: 4 :: l) = classical 6 (5 :: 4 :: l) := by
  decide +kernel

lemma c6_5_5 : ∀ l ∈ allLists 6 4, reform 6 (5 :: 5 :: l) = classical 6 (5 :: 5 :: l) := by
  decide +kernel

lemma c6 : ∀ x ∈ List.range 6, ∀ y ∈ List.range 6, ∀ l ∈ allLists 6 4,
    reform 6 (x :: y :: l) = classical 6 (x :: y :: l) := by
  intro x hx y hy
  rw [List.mem_range] at hx hy
  interval_cases x <;> interval_cases y
  · exact c6_0_0
  · exact c6_0_1
  · exact c6_0_2
  · exact c6_0_3
  · exact c6_0_4
  · exact c6_0_5
  · exact c6_1_0
  · exact c6_1_1
  · exact c6_1_2
  · exact c6_1_3
  · exact c6_1_4
  · exact c6_1_5
  · exact c6_2_0
  · exact c6_2_1
  · exact c6_2_2
  · exact c6_2_3
  · exact c6_2_4
  · exact c6_2_5
  · exact c6_3_0
  · exact c6_3_1
  · exact c6_3_2
  · exact c6_3_3
  · exact c6_3_4
  · exact c6_3_5
  · exact c6_4_0
  · exact c6_4_1
  · exact c6_4_2
  · exact c6_4_3
  · exact c6_4_4
  · exact c6_4_5
  · exact c6_5_0
  · exact c6_5_1
  · exact c6_5_2
  · exact c6_5_3
  · exact c6_5_4
  · exact c6_5_5

end OMA.S_mo_124475.Proof

open OMA.S_mo_124475.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_124475.main := by
  intro n hn a hl h
  interval_cases n
  · exact c0 a (mem_allLists 0 0 a hl h)
  · exact c1 a (mem_allLists 1 1 a hl h)
  · exact c2 a (mem_allLists 2 2 a hl h)
  · exact c3 a (mem_allLists 3 3 a hl h)
  · exact c4 a (mem_allLists 4 4 a hl h)
  · exact c5 a (mem_allLists 5 5 a hl h)
  · match a, hl, h with
    | x :: y :: l, hl, h =>
      exact c6 x (List.mem_range.2 (h x (by simp))) y (List.mem_range.2 (h y (by simp))) l
        (mem_allLists 6 4 l (by simpa using hl) (fun z hz => h z (by simp [hz])))

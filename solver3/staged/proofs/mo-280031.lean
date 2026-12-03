import OMAStatements.S_mo_280031
import Mathlib

open OMA.S_mo_280031 in
theorem OMA.solution : type_of% @OMA.S_mo_280031.main := by
  intro n hn a
  obtain ⟨i0, i1, h01⟩ : ∃ i0 i1 : Fin n, i0 ≠ i1 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hb : ∀ i, |a i| ≤ ∑ j, |a j| := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
  have hs : 0 ≤ ∑ j, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg (a j)
  by_cases h : a i0 = 0 ∧ a i1 = 0
  · refine ⟨fun i => if i = i0 then 1 else 0, ⟨i0, by simp⟩, ?_, fun i => ?_⟩
    · simp [h.1]
    · by_cases hi : i = i0
      · simp only [hi, if_true, abs_one]; linarith
      · simp only [hi, if_false, abs_zero]; linarith
  · refine ⟨fun i => if i = i0 then a i1 else if i = i1 then -a i0 else 0, ?_, ?_, fun i => ?_⟩
    · by_cases h1 : a i1 = 0
      · have h0 : a i0 ≠ 0 := fun h0 => h ⟨h0, h1⟩
        exact ⟨i1, by simp [h01.symm, h0]⟩
      · exact ⟨i0, by simp [h1]⟩
    · have key : ∀ i, a i * (if i = i0 then a i1 else if i = i1 then -a i0 else 0) =
          (if i = i0 then a i0 * a i1 else 0) + (if i = i1 then -(a i1 * a i0) else 0) := by
        intro i
        by_cases hi0 : i = i0
        · subst hi0; simp [h01]
        · by_cases hi1 : i = i1
          · subst hi1; simp [hi0]
          · simp [hi0, hi1]
      rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib]
      simp
      ring
    · have b0 := hb i0
      have b1 := hb i1
      by_cases hi0 : i = i0
      · simp only [hi0, if_true]; linarith
      · by_cases hi1 : i = i1
        · simp only [hi1, h01.symm, if_true, if_false, abs_neg]; linarith
        · simp only [hi0, hi1, if_false, abs_zero]; linarith

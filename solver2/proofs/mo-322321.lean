import OMAStatements.S_mo_322321
import Mathlib

open OMA.S_mo_322321 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322321.main) := by
  intro h
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => -(x - 1) ^ 2) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  obtain ⟨x, ⟨hfeas, -⟩, hcard⟩ := h 1 2 (fun _ _ x => -(x - 1) ^ 2) (fun _ => 0) (fun _ => 0)
    (fun _ _ => hconc)
    ⟨fun _ => 1, ⟨⟨fun _ => zero_le_one, fun i => by simp⟩, fun y _ => by simp⟩⟩
  have hc := hfeas.2 0
  rw [Fin.sum_univ_two] at hc
  have hs0 : (x 0 - 1) ^ 2 = 0 := by
    linarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 1)]
  have hs1 : (x 1 - 1) ^ 2 = 0 := by
    linarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 1)]
  have h0 : x 0 = 1 := by
    have : x 0 - 1 = 0 := by simpa using hs0
    linarith
  have h1 : x 1 = 1 := by
    have : x 1 - 1 = 0 := by simpa using hs1
    linarith
  have hall : (Finset.univ.filter fun j => x j ≠ 0) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro j _
    fin_cases j
    · simp [h0]
    · simp [h1]
  rw [hall] at hcard
  simp at hcard

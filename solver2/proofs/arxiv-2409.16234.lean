import OMAStatements.S_arxiv_2409_16234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_16234.main := by
  intro c
  constructor
  · intro h
    have := h 1 1 one_pos one_pos
    linarith
  · intro hc x y hx hy
    have hs : 0 ≤ x ^ 2 * y := by positivity
    obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ w ^ 2 = x ^ 2 * y :=
      ⟨Real.sqrt (x ^ 2 * y), Real.sqrt_nonneg _, Real.sq_sqrt hs⟩
    have h2 : 2 * w ≤ x ^ 2 + y := by
      have : (2 * w) ^ 2 ≤ (x ^ 2 + y) ^ 2 := by nlinarith [sq_nonneg (x ^ 2 - y)]
      exact le_of_sq_le_sq this (by positivity)
    have h4 : x ^ 4 * y ^ 2 = w ^ 4 := by
      calc x ^ 4 * y ^ 2 = (x ^ 2 * y) ^ 2 := by ring
        _ = w ^ 4 := by rw [← hw]; ring
    have h3 : c * x ^ 2 * y ≤ 3 * w ^ 2 := by
      rw [hw]; nlinarith [mul_le_mul_of_nonneg_right hc hs]
    have h5 : 0 ≤ w * ((w - 1) ^ 2 * (w + 2)) := by positivity
    nlinarith

import OMAStatements.S_mo_347833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347833.main := by
  intro ε hε hε1 φ₁ φ₂ K hsum h1 h2 hL
  have hm : (-ε) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hp : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have e1 : φ₁ ε = 0 := h1 ε hp le_rfl
  have e2 : φ₂ (-ε) = 0 := h2 (-ε) hm le_rfl
  have e3 : φ₁ (-ε) = 1 := by
    have := hsum (-ε) hm
    rw [e2] at this
    linarith
  have hd := hL.dist_le_mul (-ε) hm ε hp
  rw [Real.dist_eq, Real.dist_eq, e1, e3] at hd
  have habs : |(-ε) - ε| = 2 * ε := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [habs] at hd
  norm_num at hd
  rw [div_le_iff₀ (by linarith)]
  linarith

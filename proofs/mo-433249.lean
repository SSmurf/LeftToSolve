import OMAStatements.S_mo_433249
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433249.main := by
  intro a ha
  have key : (OMA.S_mo_433249.loopValue a)^2 * a^4 = (a^4+1)^2 := by
    unfold OMA.S_mo_433249.loopValue; field_simp
  simp only [OMA.S_mo_433249.oneDimensional, OMA.S_mo_433249.closureBracket]
  generalize OMA.S_mo_433249.loopValue a = d at key ⊢
  constructor
  · rintro ⟨⟨u, v, huv⟩, c, hc⟩
    have hd0 : d ≠ 0 := by
      rintro rfl; apply huv; ring
    have h1 := hc 0 1 1 0
    have h2 := hc 0 1 0 1
    have hc1 : d = c := by
      apply mul_right_cancel₀ hd0; linear_combination h2
    have hd2 : d ^ 2 = 1 := by
      apply mul_left_cancel₀ hd0; rw [← hc1] at h1; linear_combination -h1
    have h8 : a ^ 8 + a ^ 4 + 1 = 0 := by
      rw [hd2] at key; linear_combination -key
    refine ⟨by linear_combination (a ^ 4 - 1) * h8, fun h => ?_⟩
    have : (3 : ℂ) = 0 := by linear_combination h8 - (a ^ 4 + 2) * h
    norm_num at this
  · rintro ⟨h12, h4⟩
    have h8 : a ^ 8 + a ^ 4 + 1 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h4); linear_combination h12
    have hd2 : d ^ 2 = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero 4 ha); rw [key]; linear_combination h8
    refine ⟨⟨1, 0, ?_⟩, d, ?_⟩
    · have : (1 : ℂ) * (1 * d ^ 2 + 0 * d) + 0 * (1 * d + 0 * d ^ 2) = 1 := by linear_combination hd2
      rw [this]; exact one_ne_zero
    · intro x y u v
      linear_combination (-y * u * d) * hd2

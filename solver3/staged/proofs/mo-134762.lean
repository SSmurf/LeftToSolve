import OMAStatements.S_mo_134762
import Mathlib

namespace OMA.S_mo_134762.Proof

theorem key {n : ℕ} (u v : Fin n → ℝ) (s : ℝ) :
    (∏ i, ((1 - u i) * s ^ 2 - 2 * v i * s + (1 + u i))) =
      (s ^ 2 + 1) ^ n * OMA.S_mo_134762.productAt u v ((s ^ 2 - 1) / (s ^ 2 + 1)) (2 * s / (s ^ 2 + 1)) := by
  have hs : (s ^ 2 + 1) ≠ 0 := by positivity
  have hn : (s ^ 2 + 1) ^ n = ∏ _i : Fin n, (s ^ 2 + 1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [OMA.S_mo_134762.productAt, hn, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  field_simp
  ring

end OMA.S_mo_134762.Proof

open OMA.S_mo_134762.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_134762.main := by
  intro n _ u v _ _
  constructor
  · intro h s
    have hs : (0 : ℝ) < s ^ 2 + 1 := by positivity
    rw [OMA.S_mo_134762.polynomialTest, key]
    refine mul_lt_mul_of_pos_left (h _ _ ?_ ?_) (pow_pos hs n)
    · field_simp
      ring
    · left
      intro h1
      rw [div_eq_one_iff_eq hs.ne'] at h1
      linarith
  · intro h x y hxy hne
    have hx : x ≠ 1 := by
      intro hx
      subst hx
      rcases hne with h1 | h1
      · exact h1 rfl
      · apply h1
        nlinarith
    have hx' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    have hs := h (y / (1 - x))
    rw [OMA.S_mo_134762.polynomialTest, key] at hs
    have hpos : (0 : ℝ) < (y / (1 - x)) ^ 2 + 1 := by positivity
    have h2 := lt_of_mul_lt_mul_left hs (pow_pos hpos n).le
    have e1 : ((y / (1 - x)) ^ 2 - 1) / ((y / (1 - x)) ^ 2 + 1) = x := by
      rw [div_eq_iff hpos.ne']
      field_simp
      nlinarith
    have e2 : 2 * (y / (1 - x)) / ((y / (1 - x)) ^ 2 + 1) = y := by
      rw [div_eq_iff hpos.ne']
      field_simp
      linear_combination (-y) * hxy
    rw [e1, e2] at h2
    exact h2

import OMAStatements.S_mo_285217
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_285217.main := by
  intro n d hn X y ℓ p lam L _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro β
    congr 1
    rw [← Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ hn'.ne']
  · intro β γ
    have e : ∀ a s : ℝ, a / n + s = (a + n * s) / n := by
      intro a s; field_simp
    rw [e, e, div_le_div_iff_of_pos_right hn']

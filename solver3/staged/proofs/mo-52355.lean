import OMAStatements.S_mo_52355
import Mathlib

open OMA.S_mo_52355 in
theorem OMA.solution : type_of% @OMA.S_mo_52355.main := by
  intro q h0 h1 hm1
  have hq2 : q ^ 2 ≠ 1 := by
    intro h
    have : (q - 1) * (q + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h1 (by linarith)
    · exact hm1 (by linarith)
  have hpos : 0 < 1 - q ^ 2 + q ^ 4 := by nlinarith [sq_nonneg (q ^ 2 - 1), sq_nonneg q, sq_nonneg (q ^ 2)]
  have hq2p : 0 < q ^ 2 := by positivity
  have h12 : q ^ 12 ≠ 1 := by
    intro h
    have e : q ^ 12 - 1 = (q ^ 2 - 1) * (q ^ 10 + q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) := by ring
    have hp : 0 < q ^ 10 + q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1 := by positivity
    have : (q ^ 2 - 1) * (q ^ 10 + q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) = 0 := by rw [← e, h, sub_self]
    rcases mul_eq_zero.1 this with h' | h'
    · exact hq2 (by linarith)
    · linarith
  have hd1 : q - q⁻¹ ≠ 0 := by
    intro h
    apply hq2
    field_simp at h
    linarith
  have hd6 : q ^ 6 - (q ^ 6)⁻¹ ≠ 0 := by
    intro h
    apply h12
    have h6 : q ^ 6 ≠ 0 := pow_ne_zero _ h0
    field_simp at h
    nlinarith
  unfold qint
  rw [div_eq_div_iff (div_ne_zero hd6 hd1) hpos.ne']
  field_simp
  ring

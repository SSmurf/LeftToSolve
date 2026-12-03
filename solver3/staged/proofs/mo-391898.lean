import OMAStatements.S_mo_391898
import Mathlib

open OMA.S_mo_391898 in
theorem OMA.solution : type_of% @OMA.S_mo_391898.main := by
  intro A B C D u v k hk hD
  have h1 : (1 + k) ≠ 0 := by positivity
  have key : (A - (k*v) • (C-A)) - (A + (k*u/(1+k)) • (B-A))
      = (-k) • (D - (A + (k*u/(1+k)) • (B-A))) := by
    obtain ⟨c, hc⟩ : ∃ c, u = c * (1 + k) := ⟨u / (1+k), by field_simp⟩
    have h2 : k*u/(1+k) = k * c := by rw [hc]; field_simp
    rw [h2, hD, hc]
    module
  refine ⟨_, _, rfl, rfl, key, ?_⟩
  intro hne
  rw [key, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hk]
  have : ‖D - (A + (k*u/(1+k)) • (B-A))‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
  field_simp

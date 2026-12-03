import OMAStatements.S_mo_240076
import Mathlib

namespace OMA.Aux240076

open Polynomial

theorem irr (k : ℕ) : Irreducible (X ^ 4 + C ((4 * k + 2 : ℕ) : ℤ) : Polynomial ℤ) := by
  have hmon : (X ^ 4 + C ((4 * k + 2 : ℕ) : ℤ) : Polynomial ℤ).Monic :=
    monic_X_pow_add_C _ (by norm_num)
  have hdeg : degree (X ^ 4 + C ((4 * k + 2 : ℕ) : ℤ) : Polynomial ℤ) = ((4 : ℕ) : WithBot ℕ) :=
    degree_X_pow_add_C (by norm_num) _
  have hP : (Ideal.span ({2} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
  apply irreducible_of_eisenstein_criterion hP
  · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
    intro h
    have := Int.eq_one_of_dvd_one (by norm_num) h
    omega
  · intro n hn
    rw [hdeg] at hn
    have hn4 : n < 4 := by exact_mod_cast hn
    rw [coeff_add, coeff_X_pow, coeff_C, Ideal.mem_span_singleton]
    rw [if_neg (by omega)]
    by_cases h0 : n = 0
    · rw [if_pos h0, zero_add]
      exact ⟨2 * k + 1, by push_cast; ring⟩
    · rw [if_neg h0]; simp
  · rw [hdeg]; norm_num
  · rw [coeff_add, coeff_X_pow, coeff_C, if_neg (by norm_num), if_pos rfl, zero_add,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    push_cast at hc
    omega
  · exact hmon.isPrimitive

end OMA.Aux240076

open OMA.Aux240076 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_240076.main := by
  apply Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => ((12 * ((4 * k + 2 : ℕ) : ℤ), 0) : ℤ × ℤ))
  · intro a b h
    have := (Prod.ext_iff.1 h).1
    simp only at this
    push_cast at this
    omega
  · intro k
    refine ⟨1, 0, 0, 0, ((4 * k + 2 : ℕ) : ℤ), one_ne_zero, ?_, by ring, by ring⟩
    have e : (C (1 : ℤ) * X ^ 4 + C 0 * X ^ 3 + C 0 * X ^ 2 + C 0 * X
        + C ((4 * k + 2 : ℕ) : ℤ) : Polynomial ℤ) = X ^ 4 + C ((4 * k + 2 : ℕ) : ℤ) := by
      simp
    rw [e]
    exact irr k

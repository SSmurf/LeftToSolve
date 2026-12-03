import OMAStatements.S_mo_468427
import Mathlib

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_468427.main := by
  intro s hs
  have hs1 : 1 < s.re := by linarith
  have hs2 : 1 < (s - 1).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hf : LSeriesHasSum
      (fun n => ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n) s (riemannZeta s) :=
    LSeriesHasSum_zeta hs1
  have hg : LSeriesHasSum
      (fun n => ((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n) s
      (riemannZeta (s - 1)) := by
    have h1 : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ (s - 1)) (riemannZeta (s - 1)) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hs2]
      exact (Complex.summable_one_div_nat_cpow.mpr hs2).hasSum
    unfold LSeriesHasSum
    convert h1 using 1
    funext n
    rw [LSeries.term_def]
    split_ifs with h0
    · subst h0
      have : s - 1 ≠ 0 := by
        intro h
        rw [h] at hs2
        simp at hs2
        linarith
      simp [Complex.zero_cpow this]
    · have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      rw [natCoe_apply, pow_apply, if_neg (by simp), Complex.cpow_sub _ _ hn, Complex.cpow_one]
      have : (n : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hn]
      push_cast
      field_simp
  have h := LSeriesHasSum_mul hf hg
  rw [← natCoe_mul, zeta_mul_pow_eq_sigma] at h
  have h2 : ∑' n, LSeries.term (fun n => ((sigma 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n) s n
      = riemannZeta s * riemannZeta (s - 1) := HasSum.tsum_eq h
  rw [← h2]
  refine tsum_congr fun m => ?_
  rw [LSeries.term_def]
  split_ifs with h0
  · subst h0
    simp
  · rw [natCoe_apply]

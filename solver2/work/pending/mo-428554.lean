import OMAStatements.S_mo_428554
import Mathlib

namespace OMA.Aux428554

lemma harm (n : ℕ) :
    ∑ i ∈ Finset.range n, (1:ℝ) / ((i:ℝ) + 1) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    rfl

end OMA.Aux428554

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_428554.main := by
  intro n
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by simp [ae_iff]
  have hcongr : ∫ x in (0 : ℝ)..1, (1 - x ^ n) / (1 - x)
      = ∫ x in (0 : ℝ)..1, ∑ i ∈ Finset.range n, x ^ i := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hne] with x hx _
    rw [geom_sum_eq hx, ← neg_div_neg_eq]
    congr 1 <;> ring
  rw [hcongr, intervalIntegral.integral_finsetSum
    (fun i _ => (continuous_pow i).intervalIntegrable _ _), ← OMA.Aux428554.harm]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_pow]
  simp

import OMAStatements.S_mo_368605
import Mathlib

namespace OMA.Aux368605

lemma eig_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (l : ℝ)
    (h : Module.End.HasEigenvalue (Matrix.toLin' M) l) : |l| ≤ ∑ i, ∑ j, |M i j| := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hne : v ≠ 0 := hv.2
  have hMv : M.mulVec v = l • v := by
    have := hv.apply_eq_smul
    rwa [Matrix.toLin'_apply] at this
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (funext hcon)
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|)
    ⟨i0, Finset.mem_univ _⟩
  have hkpos : 0 < |v k| := lt_of_lt_of_le (abs_pos.mpr hi0) (hk i0 (Finset.mem_univ _))
  have hrow : ∑ j, M k j * v j = l * v k := by
    have := congrFun hMv k
    simpa [Matrix.mulVec, dotProduct] using this
  have h1 : |l| * |v k| ≤ (∑ j, |M k j|) * |v k| := by
    rw [← abs_mul, ← hrow, Finset.sum_mul]
    calc |∑ j, M k j * v j| ≤ ∑ j, |M k j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |M k j| * |v k| := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ _)) (abs_nonneg _)
  have h2 : |l| ≤ ∑ j, |M k j| := le_of_mul_le_mul_right h1 hkpos
  exact h2.trans (Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
    (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ k))

end OMA.Aux368605

open MeasureTheory ProbabilityTheory OMA.Aux368605 in
theorem OMA.solution : type_of% @OMA.S_mo_368605.main := by
  intro Ω m μ _ n A lam hA hA2 hlam hev c hc
  have hS : MemLp (fun ω => ∑ i, ∑ j, |A ω i j|) 2 μ :=
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
      ((memLp_two_iff_integrable_sq (hA i j).aestronglyMeasurable).mpr (hA2 i j)).norm
  have hbound : ∀ ω, |lam ω| ≤ ∑ i, ∑ j, |A ω i j| :=
    fun ω => eig_bound (A ω) (lam ω) (hev ω).1
  have hSnn : ∀ ω, 0 ≤ ∑ i, ∑ j, |A ω i j| :=
    fun ω => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hL : MemLp lam 2 μ := hS.of_le hlam.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hSnn ω)]
      exact hbound ω)
  refine (meas_ge_le_variance_div_sq hL hc).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (sq_nonneg c)
  calc variance lam μ ≤ μ[lam ^ 2] := variance_le_expectation_sq hlam.aestronglyMeasurable
    _ ≤ ∫ ω, (∑ i, ∑ j, |A ω i j|)^2 ∂μ := by
        apply integral_mono hL.integrable_sq hS.integrable_sq
        intro ω
        show lam ω ^ 2 ≤ (∑ i, ∑ j, |A ω i j|)^2
        rw [← sq_abs (lam ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbound ω) 2

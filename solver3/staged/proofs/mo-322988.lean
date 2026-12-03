import OMAStatements.S_mo_322988
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_322988.Proof

noncomputable def ν : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

theorem ν_prob : IsProbabilityMeasure ν := by
  constructor
  simp only [ν, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem ν_integral (f : Bool → ℝ) : ∫ b, f b ∂ν = (f true + f false) / 2 := by
  unfold ν
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp
  ring

theorem ν_map (f : Bool → ℝ) :
    ν.map f = (2⁻¹ : ENNReal) • (Measure.dirac (f true) + Measure.dirac (f false)) := by
  have hf : Measurable f := measurable_of_finite f
  unfold ν
  rw [Measure.map_smul, Measure.map_add _ _ hf, Measure.map_dirac' hf, Measure.map_dirac' hf]

/-- The sign of the coin. -/
def s : Bool → ℝ
  | true => 1
  | false => -1

theorem s_true : s true = 1 := rfl

theorem s_false : s false = -1 := rfl

/-- The process: the coin's sign, flipped at time `2`. -/
noncomputable def Y (t : ℤ) (b : Bool) : ℝ := if t = 2 then -s b else s b

theorem cov_Y (t u : ℤ) :
    covariance (Y t) (Y u) ν = (if t = 2 then -1 else 1) * (if u = 2 then -1 else 1) := by
  unfold covariance
  simp only [ν_integral, Y, s_true, s_false]
  split_ifs <;> norm_num

end OMA.S_mo_322988.Proof

open OMA.S_mo_322988 OMA.S_mo_322988.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_322988.main := by
  constructor
  · intro Ω _ μ X _ _ hW i j k l h
    have d1 : windowCovariance μ X 0 1 1 = windowCovariance μ X 0 0 0 :=
      congrFun (congrFun (hW 1) 0) 0
    have d2 : windowCovariance μ X 0 2 2 = windowCovariance μ X 0 0 0 :=
      (show windowCovariance μ X 0 2 2 = windowCovariance μ X 0 1 1 from
        congrFun (congrFun (hW 1) 1) 1).trans d1
    have d3 : windowCovariance μ X 0 1 2 = windowCovariance μ X 0 0 1 :=
      congrFun (congrFun (hW 1) 0) 1
    have d4 : windowCovariance μ X 0 2 1 = windowCovariance μ X 0 1 0 :=
      congrFun (congrFun (hW 1) 1) 0
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first
      | rfl
      | (exfalso; revert h; decide)
      | exact d1
      | exact d1.symm
      | exact d2
      | exact d2.symm
      | exact d3
      | exact d3.symm
      | exact d4
      | exact d4.symm
      | exact d1.trans d2.symm
      | exact d2.trans d1.symm
  · refine ⟨Bool, inferInstance, ν, Y, 1, ν_prob, one_pos, ?_, ?_⟩
    · intro t
      have := ν_prob
      refine ⟨MemLp.of_discrete, ?_, ?_⟩
      · rw [cov_Y]
        split_ifs <;> norm_num
      · rw [ν_map, ν_map]
        simp only [Y, s_true, s_false, show ¬ ((0:ℤ) = 2) by norm_num, if_false]
        split_ifs
        · simp [add_comm]
        · rfl
    · intro hT
      have h := hT 0 1 1 2 (by simp)
      simp only [windowCovariance, cov_Y] at h
      norm_num at h

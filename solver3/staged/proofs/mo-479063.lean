import OMAStatements.S_mo_479063
import Mathlib

namespace OMA.S_mo_479063.Proof

open scoped Nat

/-- The double series: term `m` of `cosh (1 / k) - 1`. -/
noncomputable def F (m k : ℕ) : ℝ := (1 / (k : ℝ)) ^ (2 * (m + 1)) / ((2 * (m + 1))! : ℝ)

lemma F_nonneg (m k : ℕ) : 0 ≤ F m k := by
  unfold F
  positivity

lemma hasSum_F (k : ℕ) : HasSum (fun m => F m k) (Real.cosh (1 / (k : ℝ)) - 1) := by
  have h := (hasSum_nat_add_iff' 1).2 (Real.hasSum_cosh (1 / (k : ℝ)))
  simpa [F] using h

lemma cosh_sub_one_le (x : ℝ) (hx : |x| ≤ 1) : Real.cosh x - 1 ≤ x ^ 2 := by
  have h1 := Real.cosh_le_exp_half_sq x
  have hx2 : x ^ 2 ≤ 1 := by
    have := sq_le_one_iff_abs_le_one x
    exact this.2 hx
  have h2 : |x ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h3 := Real.abs_exp_sub_one_le h2
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2 / 2)] at h3
  have h4 := (abs_le.1 h3).2
  linarith

lemma summable_cosh : Summable (fun k : ℕ => Real.cosh (1 / (k : ℝ)) - 1) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  · linarith [Real.one_le_cosh (1 / (k : ℝ))]
  · have hk : |1 / (k : ℝ)| ≤ 1 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h]
      · rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    have := cosh_sub_one_le (1 / (k : ℝ)) hk
    rwa [one_div_pow] at this

lemma summable_F : Summable (Function.uncurry fun k m : ℕ => F m k) := by
  refine (summable_prod_of_nonneg (f := Function.uncurry fun k m : ℕ => F m k)
    (fun p => F_nonneg p.2 p.1)).2 ⟨fun k => (hasSum_F k).summable, ?_⟩
  have e : (fun k : ℕ => ∑' m, Function.uncurry (fun k m : ℕ => F m k) (k, m)) =
      fun k : ℕ => Real.cosh (1 / (k : ℝ)) - 1 := by
    funext k
    exact (hasSum_F k).tsum_eq
  rw [e]
  exact summable_cosh

lemma real_identity :
    ∑' m : ℕ, (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * (m + 1))) / ((2 * (m + 1))! : ℝ) =
      ∑' n : ℕ, (Real.cosh (1 / ((n : ℝ) + 1)) - 1) := by
  have h1 : ∀ m : ℕ, (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * (m + 1))) / ((2 * (m + 1))! : ℝ) =
      ∑' k : ℕ, F m k := by
    intro m
    rw [← tsum_div_const]
    refine tsum_congr fun k => ?_
    rw [F, one_div_pow]
  rw [tsum_congr h1, summable_F.tsum_comm, tsum_congr fun k => (hasSum_F k).tsum_eq,
    summable_cosh.tsum_eq_zero_add]
  simp

end OMA.S_mo_479063.Proof

open OMA.S_mo_479063.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_479063.main := by
  rw [← real_identity, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < 2 * (n + 1)), Complex.ofReal_div,
    Complex.ofReal_tsum]
  push_cast
  rfl

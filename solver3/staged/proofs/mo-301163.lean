import OMAStatements.S_mo_301163
import Mathlib

namespace OMA.S_mo_301163.Proof

open InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem lemF (V : E →ₗᵢ[ℂ] E) (η : ℝ)
    (hV : ∀ x : E, ‖x‖ = 1 → ‖rankOne ℂ (V x) (V x) - rankOne ℂ x x‖ ≤ η) (y : E) :
    ∃ c : ℂ, ‖V y - c • y‖ ≤ η * ‖y‖ := by
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  have hy' : (0 : ℝ) < ‖y‖ := norm_pos_iff.2 hy
  set u : E := ((‖y‖⁻¹ : ℝ) : ℂ) • y with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hy'.ne']
  have hyu : y = ((‖y‖ : ℝ) : ℂ) • u := by
    rw [hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hy'.ne', Complex.ofReal_one, one_smul]
  have hT := hV u hu1
  have hVu : ‖V u‖ = 1 := by rw [V.norm_map, hu1]
  have h1 : (rankOne ℂ (V u) (V u) - rankOne ℂ u u) (V u) = V u - inner ℂ u (V u) • u := by
    rw [sub_apply, rankOne_apply, rankOne_apply, inner_self_eq_norm_sq_to_K,
      hVu]
    simp
  have h2 : ‖V u - inner ℂ u (V u) • u‖ ≤ η := by
    rw [← h1]
    calc ‖(rankOne ℂ (V u) (V u) - rankOne ℂ u u) (V u)‖
        ≤ ‖rankOne ℂ (V u) (V u) - rankOne ℂ u u‖ * ‖V u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ η := by rw [hVu, mul_one]; exact hT
  refine ⟨inner ℂ u (V u), ?_⟩
  have hVy : V y = ((‖y‖ : ℝ) : ℂ) • V u := by
    conv_lhs => rw [hyu]
    exact map_smul V _ _
  have h3 : V y - inner ℂ u (V u) • y
      = ((‖y‖ : ℝ) : ℂ) • (V u - inner ℂ u (V u) • u) := by
    rw [smul_sub, smul_comm ((‖y‖ : ℝ) : ℂ) (inner ℂ u (V u)) u, ← hyu, ← hVy]
  rw [h3, norm_smul, Complex.norm_real, norm_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 hy'.le

theorem lemG (V : E →ₗᵢ[ℂ] E) (η : ℝ) (hη : 0 ≤ η) (a : E) (ha : ‖a‖ = 1)
    (hF : ∀ y : E, ∃ c : ℂ, ‖V y - c • y‖ ≤ η * ‖y‖) (hVa : ‖V a - a‖ ≤ η)
    (z : E) (hz : ‖z‖ = 1) (haz : inner ℂ a z = 0) : ‖V z - z‖ ≤ 9 * η := by
  obtain ⟨cz, hcz⟩ := hF z
  obtain ⟨c, hc⟩ := hF (a + z)
  rw [hz, mul_one] at hcz
  have hnorm : ‖a + z‖ ≤ 2 := by
    calc ‖a + z‖ ≤ ‖a‖ + ‖z‖ := norm_add_le _ _
      _ = 2 := by rw [ha, hz]; norm_num
  have hc' : ‖V (a + z) - c • (a + z)‖ ≤ 2 * η := by
    calc ‖V (a + z) - c • (a + z)‖ ≤ η * ‖a + z‖ := hc
      _ ≤ η * 2 := mul_le_mul_of_nonneg_left hnorm hη
      _ = 2 * η := mul_comm _ _
  set Er : E := (1 - c) • a + (cz - c) • z with hEr
  have hE : Er = -(V a - a) - (V z - cz • z) + (V (a + z) - c • (a + z)) := by
    rw [hEr, map_add, smul_add, sub_smul, sub_smul, one_smul]
    abel
  have hEn : ‖Er‖ ≤ 4 * η := by
    rw [hE]
    calc ‖-(V a - a) - (V z - cz • z) + (V (a + z) - c • (a + z))‖
        ≤ ‖-(V a - a) - (V z - cz • z)‖ + ‖V (a + z) - c • (a + z)‖ := norm_add_le _ _
      _ ≤ (‖-(V a - a)‖ + ‖V z - cz • z‖) + ‖V (a + z) - c • (a + z)‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ (η + η) + 2 * η := by
          rw [norm_neg]
          gcongr
      _ = 4 * η := by ring
  have hza : inner ℂ z a = 0 := inner_eq_zero_symm.1 haz
  have i1 : inner ℂ a Er = 1 - c := by
    rw [hEr, inner_add_right, inner_smul_right, inner_smul_right, haz,
      inner_self_eq_norm_sq_to_K, ha]
    simp
  have i2 : inner ℂ z Er = cz - c := by
    rw [hEr, inner_add_right, inner_smul_right, inner_smul_right, hza,
      inner_self_eq_norm_sq_to_K, hz]
    simp
  have b1 : ‖1 - c‖ ≤ 4 * η := by
    rw [← i1]
    calc ‖inner ℂ a Er‖ ≤ ‖a‖ * ‖Er‖ := norm_inner_le_norm _ _
      _ ≤ 4 * η := by rw [ha, one_mul]; exact hEn
  have b2 : ‖cz - c‖ ≤ 4 * η := by
    rw [← i2]
    calc ‖inner ℂ z Er‖ ≤ ‖z‖ * ‖Er‖ := norm_inner_le_norm _ _
      _ ≤ 4 * η := by rw [hz, one_mul]; exact hEn
  have b3 : ‖cz - 1‖ ≤ 8 * η := by
    have : cz - 1 = (cz - c) - (1 - c) := by ring
    rw [this]
    calc ‖(cz - c) - (1 - c)‖ ≤ ‖cz - c‖ + ‖1 - c‖ := norm_sub_le _ _
      _ ≤ 8 * η := by linarith
  have hdec : V z - z = (V z - cz • z) + (cz - 1) • z := by
    rw [sub_smul, one_smul]
    abel
  rw [hdec]
  calc ‖(V z - cz • z) + (cz - 1) • z‖ ≤ ‖V z - cz • z‖ + ‖(cz - 1) • z‖ := norm_add_le _ _
    _ ≤ η + 8 * η := by
        rw [norm_smul, hz, mul_one]
        linarith
    _ = 9 * η := by ring

theorem lemH (V : E →ₗᵢ[ℂ] E) (η : ℝ) (hη : 0 ≤ η) (a : E) (ha : ‖a‖ = 1)
    (hV : ∀ x : E, ‖x‖ = 1 → ‖rankOne ℂ (V x) (V x) - rankOne ℂ x x‖ ≤ η)
    (hVa : ‖V a - a‖ ≤ η) (x : E) (hx : ‖x‖ = 1) : ‖V x - x‖ ≤ 19 * η := by
  have hF := lemF V η hV
  set α : ℂ := inner ℂ a x with hα
  set z : E := x - α • a with hz
  have hαn : ‖α‖ ≤ 1 := by
    calc ‖α‖ ≤ ‖a‖ * ‖x‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [ha, hx, mul_one]
  have haz : inner ℂ a z = 0 := by
    rw [hz, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ha]
    simp [hα]
  have hzn : ‖z‖ ≤ 2 := by
    calc ‖z‖ ≤ ‖x‖ + ‖α • a‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [hx, norm_smul, ha, mul_one]; linarith
      _ = 2 := by norm_num
  have hVz : ‖V z - z‖ ≤ 18 * η := by
    by_cases hz0 : z = 0
    · rw [hz0, map_zero, sub_zero, norm_zero]
      positivity
    · have hzpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz0
      set w : E := ((‖z‖⁻¹ : ℝ) : ℂ) • z with hw
      have hw1 : ‖w‖ = 1 := by
        rw [hw, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hzpos.ne']
      have hzw : z = ((‖z‖ : ℝ) : ℂ) • w := by
        rw [hw, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hzpos.ne', Complex.ofReal_one,
          one_smul]
      have haw : inner ℂ a w = 0 := by
        rw [hw, inner_smul_right, haz, mul_zero]
      have hG := lemG V η hη a ha hF hVa w hw1 haw
      have hVzw : V z - z = ((‖z‖ : ℝ) : ℂ) • (V w - w) := by
        have h1 : V z = ((‖z‖ : ℝ) : ℂ) • V w := by
          conv_lhs => rw [hzw]
          exact map_smul V _ _
        rw [smul_sub, ← hzw, ← h1]
      rw [hVzw, norm_smul, Complex.norm_real, norm_norm]
      calc ‖z‖ * ‖V w - w‖ ≤ 2 * (9 * η) := mul_le_mul hzn hG (norm_nonneg _) (by norm_num)
        _ = 18 * η := by ring
  have hdec : V x - x = α • (V a - a) + (V z - z) := by
    have hxz : x = α • a + z := by rw [hz]; abel
    conv_lhs => rw [hxz]
    rw [map_add, map_smul, smul_sub]
    abel
  rw [hdec]
  calc ‖α • (V a - a) + (V z - z)‖ ≤ ‖α • (V a - a)‖ + ‖V z - z‖ := norm_add_le _ _
    _ ≤ 1 * η + 18 * η := by
        rw [norm_smul]
        gcongr
    _ = 19 * η := by ring

end OMA.S_mo_301163.Proof

open InnerProductSpace OMA.S_mo_301163 OMA.S_mo_301163.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_301163.main := by
  intro E _ _ U a ha hpd
  constructor
  · intro hs ε hε
    obtain ⟨δ, hδ, h⟩ := hs (ε / 4) (by linarith)
    refine ⟨δ, hδ, fun t ht x hx => ?_⟩
    have h1 := h t ht x hx
    have hUx : ‖U t x‖ = 1 := by rw [(U t).norm_map, hx]
    have hdec : rankOne ℂ (U t x) (U t x) - rankOne ℂ x x
        = rankOne ℂ (U t x - x) (U t x) + rankOne ℂ x (U t x - x) := by
      rw [map_sub, map_sub, sub_apply]
      abel
    rw [hdec]
    calc 2 * ‖rankOne ℂ (U t x - x) (U t x) + rankOne ℂ x (U t x - x)‖
        ≤ 2 * (‖rankOne ℂ (U t x - x) (U t x)‖ + ‖rankOne ℂ x (U t x - x)‖) := by
          gcongr
          exact norm_add_le _ _
      _ = 4 * ‖U t x - x‖ := by
          rw [norm_rankOne, norm_rankOne, hUx, hx]
          ring
      _ ≤ ε := by linarith
  · intro hh ε hε
    obtain ⟨δ1, hδ1, h1⟩ := hh (2 * (ε / 19)) (by positivity)
    obtain ⟨δ2, hδ2, h2⟩ := hpd (ε / 19) (by positivity)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun t ht x hx => ?_⟩
    have ht1 : |t| < δ1 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : |t| < δ2 := lt_of_lt_of_le ht (min_le_right _ _)
    have hV : ∀ y : E, ‖y‖ = 1 → ‖rankOne ℂ (U t y) (U t y) - rankOne ℂ y y‖ ≤ ε / 19 := by
      intro y hy
      have := h1 t ht1 y hy
      linarith
    have := lemH (U t) (ε / 19) (by positivity) a ha hV (h2 t ht2) x hx
    linarith

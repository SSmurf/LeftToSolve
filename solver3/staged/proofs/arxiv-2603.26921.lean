import OMAStatements.S_arxiv_2603_26921
import Mathlib

open OMA.S_arxiv_2603_26921 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26921.main := by
  intro C φ gCa gK gL VCa VK VL V₁ V₂ V₃ V₄ I _ hCa hK hL _ _
  have hg : ∀ a b : ℝ, Continuous (gate a b) := fun a b => by
    have ht : Continuous Real.tanh := by
      have h1 : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
        funext x
        exact Real.tanh_eq_sinh_div_cosh x
      rw [h1]
      exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
    unfold gate
    exact (continuous_const.add
      (ht.comp ((continuous_id.sub continuous_const).div_const _))).div_const _
  have hg0 : ∀ a b x : ℝ, 0 ≤ gate a b x := fun a b x => by
    unfold gate
    have := Real.neg_one_lt_tanh ((x - a) / b)
    linarith
  set F : ℝ → ℝ := fun V =>
    -gCa * gate V₁ V₂ V * (V - VCa) - gK * gate V₃ V₄ V * (V - VK) - gL * (V - VL) + I with hF
  have hFc : Continuous F := by
    rw [hF]
    exact (((continuous_const.mul (hg _ _)).mul (continuous_id.sub continuous_const)).sub
      ((continuous_const.mul (hg _ _)).mul (continuous_id.sub continuous_const))).sub
      (continuous_const.mul (continuous_id.sub continuous_const)) |>.add continuous_const
  set a := min (min VCa VK) (VL + I / gL) with ha
  set b := max (max VCa VK) (VL + I / gL) with hb
  have hab : a ≤ b := le_trans (min_le_right _ _) (le_max_right _ _)
  have hI : gL * (I / gL) = I := mul_div_cancel₀ I hL.ne'
  have hFb : F b ≤ 0 := by
    have h1 : VCa ≤ b := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : VK ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : VL + I / gL ≤ b := le_max_right _ _
    have t1 : 0 ≤ gCa * gate V₁ V₂ b * (b - VCa) :=
      mul_nonneg (mul_nonneg hCa.le (hg0 _ _ _)) (by linarith)
    have t2 : 0 ≤ gK * gate V₃ V₄ b * (b - VK) :=
      mul_nonneg (mul_nonneg hK.le (hg0 _ _ _)) (by linarith)
    have t3 : I ≤ gL * (b - VL) := by
      have := mul_le_mul_of_nonneg_left (show I / gL ≤ b - VL by linarith) hL.le
      linarith
    simp only [hF]
    linarith
  have hFa : 0 ≤ F a := by
    have h1 : a ≤ VCa := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : a ≤ VK := le_trans (min_le_left _ _) (min_le_right _ _)
    have h3 : a ≤ VL + I / gL := min_le_right _ _
    have t1 : 0 ≤ gCa * gate V₁ V₂ a * (VCa - a) :=
      mul_nonneg (mul_nonneg hCa.le (hg0 _ _ _)) (by linarith)
    have t2 : 0 ≤ gK * gate V₃ V₄ a * (VK - a) :=
      mul_nonneg (mul_nonneg hK.le (hg0 _ _ _)) (by linarith)
    have t3 : gL * (a - VL) ≤ I := by
      have := mul_le_mul_of_nonneg_left (show a - VL ≤ I / gL by linarith) hL.le
      linarith
    simp only [hF]
    linarith
  obtain ⟨V, -, hV⟩ := intermediate_value_Icc' hab hFc.continuousOn ⟨hFb, hFa⟩
  refine ⟨V, gate V₃ V₄ V, ?_, ?_⟩
  · unfold dV
    rw [div_eq_zero_iff]
    left
    exact hV
  · unfold dN
    simp

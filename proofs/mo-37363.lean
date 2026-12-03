import OMAStatements.S_mo_37363
import Mathlib

namespace OMA.Aux37363
open OMA.S_mo_37363 MeasureTheory

noncomputable def h (x : ℝ) : ℝ := 1 / (1 + |x|)

lemma h_pos (x : ℝ) : 0 < h x := by unfold h; positivity

lemma h_le_one (x : ℝ) : h x ≤ 1 := by
  unfold h
  rw [div_le_one (by positivity)]
  linarith [abs_nonneg x]

lemma h_cont : Continuous h := by
  unfold h
  exact continuous_const.div (continuous_const.add continuous_abs) (fun x => by positivity)

noncomputable def f (x : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 - h x else if n = 1 then h x else 0

noncomputable def g (n : ℕ) : ℝ := if n = 0 then 1 else 0

lemma tsum_two (a : ℕ → ℝ) (ha : ∀ n, n ≠ 0 → n ≠ 1 → a n = 0) : ∑' n, a n = a 0 + a 1 := by
  rw [tsum_eq_sum (s := {0, 1})]
  · simp
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact ha n hn.1 hn.2

lemma g_prob : IsProbSeq g := by
  refine ⟨fun n => by unfold g; split_ifs <;> norm_num, ?_⟩
  rw [tsum_two g (fun n h0 h1 => by simp [g, h0])]
  simp [g]

lemma f_prob (x : ℝ) : IsProbSeq (f x) := by
  refine ⟨fun n => ?_, ?_⟩
  · unfold f
    split_ifs
    · linarith [h_le_one x]
    · exact (h_pos x).le
    · exact le_refl _
  · rw [tsum_two (f x) (fun n h0 h1 => by simp [f, h0, h1])]
    simp [f]

lemma f_cont (n : ℕ) : Continuous (fun x => f x n) := by
  by_cases h0 : n = 0
  · have : (fun x => f x n) = fun x => 1 - h x := by funext x; simp [f, h0]
    rw [this]
    exact continuous_const.sub h_cont
  · by_cases h1 : n = 1
    · have : (fun x => f x n) = h := by funext x; simp [f, h1]
      rw [this]
      exact h_cont
    · have : (fun x => f x n) = fun _ => 0 := by funext x; simp [f, h0, h1]
      rw [this]
      exact continuous_const

lemma h_int (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable h μ :=
  (integrable_const (1:ℝ)).mono' h_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (h_pos x)]; exact h_le_one x)

lemma cost_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] : cost g f μ = 2 * ∫ x, h x ∂μ := by
  have hI := h_int μ
  have hI0 : 0 ≤ ∫ x, h x ∂μ := integral_nonneg (fun x => (h_pos x).le)
  have m0 : mixed f μ 0 = 1 - ∫ x, h x ∂μ := by
    unfold mixed
    have : (fun x => f x 0) = fun x => 1 - h x := by funext x; simp [f]
    rw [this, integral_sub (integrable_const _) hI]
    simp
  have m1 : mixed f μ 1 = ∫ x, h x ∂μ := by
    unfold mixed
    have : (fun x => f x 1) = h := by funext x; simp [f]
    rw [this]
  have mn : ∀ n, n ≠ 0 → n ≠ 1 → mixed f μ n = 0 := by
    intro n h0 h1
    unfold mixed
    have : (fun x => f x n) = fun _ => 0 := by funext x; simp [f, h0, h1]
    rw [this]
    simp
  have g0 : g 0 = 1 := by simp [g]
  have g1 : g 1 = 0 := by simp [g]
  unfold cost
  rw [tsum_two _ (fun n h0 h1 => by rw [mn n h0 h1]; simp [g, h0]), m0, m1, g0, g1]
  generalize (∫ x, h x ∂μ) = I at hI0
  rw [show (1:ℝ) - (1 - I) = I by ring, zero_sub, abs_neg, abs_of_nonneg hI0]
  ring

end OMA.Aux37363

open OMA.S_mo_37363 OMA.Aux37363 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37363.main) := by
  intro H
  obtain ⟨μ, hμ, -, hmin⟩ := H g f g_prob f_prob f_cont
  have hc : 0 < ∫ x, h x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (h_pos x).le) (h_int μ)]
    have : Function.support h = Set.univ := by
      ext x
      simp [Function.mem_support, (h_pos x).ne']
    rw [this, measure_univ]
    exact one_pos
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ∫ x, h x ∂μ := ⟨_, rfl⟩
  rw [← hcdef] at hc
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 1 / c := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have hRc : 1 / (1 + R) < c := by
    rw [div_lt_iff₀ (by positivity), hR]
    have : c * (1 + 1 / c) = c + 1 := by field_simp
    linarith
  have hν : IsProbabilityMeasure (volume.restrict (Set.Icc R (R + 1))) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hac : volume.restrict (Set.Icc R (R + 1)) ≪ volume :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hle := hmin _ hν hac
  rw [cost_eq μ, cost_eq (volume.restrict (Set.Icc R (R + 1))), ← hcdef] at hle
  have hb : ∫ x, h x ∂(volume.restrict (Set.Icc R (R + 1))) ≤ 1 / (1 + R) := by
    have : ∫ x, h x ∂(volume.restrict (Set.Icc R (R + 1)))
        ≤ ∫ x, (1 / (1 + R) : ℝ) ∂(volume.restrict (Set.Icc R (R + 1))) := by
      apply integral_mono_ae (h_int _) (integrable_const _)
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun x hx => ?_
      show h x ≤ 1/(1+R)
      unfold h
      have : R ≤ |x| := le_trans hx.1 (le_abs_self x)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    simpa using this
  linarith

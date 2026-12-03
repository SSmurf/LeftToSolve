import OMAStatements.S_mo_334579
import Mathlib

namespace OMA.Aux334579
open OMA.S_mo_334579

lemma lip (a0 a1 b0 b1 c0 c1 : E) (t t' u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    ‖triangle a0 a1 b0 b1 c0 c1 t' u v - triangle a0 a1 b0 b1 c0 c1 t u v‖
      ≤ |t' - t| * budget a0 a1 b0 b1 c0 c1 := by
  have e : triangle a0 a1 b0 b1 c0 c1 t' u v - triangle a0 a1 b0 b1 c0 c1 t u v
      = (t' - t) • ((1-u-v) • (a1-a0) + u • (b1-b0) + v • (c1-c0)) := by
    unfold triangle move
    module
  rw [e, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold budget
  calc ‖(1-u-v) • (a1-a0) + u • (b1-b0) + v • (c1-c0)‖
      ≤ ‖(1-u-v) • (a1-a0)‖ + ‖u • (b1-b0)‖ + ‖v • (c1-c0)‖ := norm_add₃_le
    _ = (1-u-v) * ‖a1-a0‖ + u * ‖b1-b0‖ + v * ‖c1-c0‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg hv,
          abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - u - v)]
    _ ≤ ‖a1-a0‖ + ‖b1-b0‖ + ‖c1-c0‖ := by
        nlinarith [mul_nonneg (add_nonneg hu hv) (norm_nonneg (a1-a0)),
          mul_nonneg (by linarith : (0:ℝ) ≤ 1 - u) (norm_nonneg (b1-b0)),
          mul_nonneg (by linarith : (0:ℝ) ≤ 1 - v) (norm_nonneg (c1-c0))]

lemma part1 (a0 a1 b0 b1 c0 c1 : E) (N : ℕ) (hN : 0 < N) (t u v : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1)
    (hc : ‖triangle a0 a1 b0 b1 c0 c1 t u v‖ = 1) :
    ∃ k : ℕ, k ≤ N ∧ |(k:ℝ)/(N:ℝ)-t| ≤ 1/(N:ℝ) ∧
      OMA.S_mo_334579.residual a0 a1 b0 b1 c0 c1 ((k:ℝ)/(N:ℝ)) u v ≤ budget a0 a1 b0 b1 c0 c1 /(N:ℝ) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have htN : 0 ≤ t * N := by positivity
  have h1 : (⌊t * N⌋₊ : ℝ) ≤ t * N := Nat.floor_le htN
  have h2 : t * N < ⌊t * N⌋₊ + 1 := Nat.lt_floor_add_one _
  have habs : |(⌊t * N⌋₊:ℝ)/N - t| ≤ 1/N := by
    have e : (⌊t * N⌋₊:ℝ)/N - t = ((⌊t * N⌋₊:ℝ) - t * N)/N := by
      field_simp
    rw [e, abs_div, abs_of_pos hNpos]
    apply div_le_div_of_nonneg_right _ hNpos.le
    rw [abs_le]
    constructor <;> linarith
  have hb : 0 ≤ budget a0 a1 b0 b1 c0 c1 := by
    unfold budget
    positivity
  refine ⟨⌊t * N⌋₊, ?_, habs, ?_⟩
  · have h3 : (⌊t * N⌋₊ : ℝ) ≤ N := by nlinarith
    exact_mod_cast h3
  · unfold OMA.S_mo_334579.residual
    calc |‖triangle a0 a1 b0 b1 c0 c1 ((⌊t * N⌋₊:ℝ)/N) u v‖ - 1|
        = |‖triangle a0 a1 b0 b1 c0 c1 ((⌊t * N⌋₊:ℝ)/N) u v‖
            - ‖triangle a0 a1 b0 b1 c0 c1 t u v‖| := by rw [hc]
      _ ≤ ‖triangle a0 a1 b0 b1 c0 c1 ((⌊t * N⌋₊:ℝ)/N) u v
            - triangle a0 a1 b0 b1 c0 c1 t u v‖ := abs_norm_sub_norm_le _ _
      _ ≤ |(⌊t * N⌋₊:ℝ)/N - t| * budget a0 a1 b0 b1 c0 c1 := lip a0 a1 b0 b1 c0 c1 _ _ u v hu hv huv
      _ ≤ (1/N) * budget a0 a1 b0 b1 c0 c1 := mul_le_mul_of_nonneg_right habs hb
      _ = budget a0 a1 b0 b1 c0 c1 / N := by ring

end OMA.Aux334579

open OMA.S_mo_334579 OMA.Aux334579 in
theorem OMA.solution : type_of% @OMA.S_mo_334579.main := by
  intro a0 a1 b0 b1 c0 c1 N hN
  refine ⟨fun t u v ht0 ht1 hu hv huv hc =>
    part1 a0 a1 b0 b1 c0 c1 N hN t u v ht0 ht1 hu hv huv hc, ?_⟩
  rintro H ⟨t, u, v, ht0, ht1, hu, hv, huv, hc⟩
  obtain ⟨k, hk, -, hres⟩ := part1 a0 a1 b0 b1 c0 c1 N hN t u v ht0 ht1 hu hv huv hc
  have := H k hk u v hu hv huv
  linarith

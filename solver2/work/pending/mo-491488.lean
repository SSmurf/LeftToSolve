import OMAStatements.S_mo_491488
import Mathlib

namespace OMA.Aux491488

open Finset

lemma exp_chord (t y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Real.exp (t * y) ≤ 1 + (Real.exp t - 1) * y := by
  have h := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (0 : ℝ)) h0 (sub_nonneg.2 h1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  rw [mul_comm t y]
  linarith

lemma sum_w (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h.symm
  ring

lemma sum_w_div (n : ℕ) (p : ℝ) :
    ((n : ℝ) + 1) * p *
        ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) / (1 + (k : ℝ))
      = 1 - (1 - p) ^ (n + 1) := by
  have h := add_pow p (1 - p) (n + 1)
  rw [add_sub_cancel, one_pow, Finset.sum_range_succ'] at h
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero] at h
  rw [mul_sum]
  have h2 : ∑ k ∈ range (n + 1), ((n : ℝ) + 1) * p *
        ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) / (1 + (k : ℝ)))
      = ∑ k ∈ range (n + 1),
        p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ((n : ℝ) + 1) * (n.choose k : ℝ) = ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    have hk : (1 + (k : ℝ)) ≠ 0 := by positivity
    have e1 : ((n : ℝ) + 1) * p * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) / (1 + (k : ℝ)))
        = (((n : ℝ) + 1) * (n.choose k : ℝ)) * (p ^ (k + 1) * (1 - p) ^ (n - k)) / (1 + (k : ℝ)) := by
      ring
    rw [e1, hc, Nat.add_sub_add_right]
    field_simp
    ring
  rw [h2]
  linarith

lemma sum_div_zero (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (0 : ℝ) ^ k * (1 - 0) ^ (n - k) / (1 + (k : ℝ)) = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h

end OMA.Aux491488

open OMA.Aux491488 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_491488.main := by
  intro Ω _ P X n p hX t m a
  have hm : m = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (p : ℝ) ^ k *
      (1 - (p : ℝ)) ^ (n - k) * Real.exp (t / (1 + (k : ℝ))) := by
    have h1 := hX.integral_comp (f := fun k : ℕ => Real.exp (t / (1 + (k : ℝ))))
      (Measurable.of_discrete).aestronglyMeasurable
    have h2 : m = ∫ ω, ((fun k : ℕ => Real.exp (t / (1 + (k : ℝ)))) ∘ X) ω ∂P := rfl
    have h3 : Finset.Iic n = Finset.range (n + 1) := by
      ext k
      simp
    rw [h2]
    erw [h1]
    rw [integral_binomial, h3]
    rfl
  refine ⟨hm, ?_⟩
  have ha : (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) / (1 + (k : ℝ))) = a := by
    have haa : a = if (p : ℝ) = 0 then 1 else
      (1 - (1 - (p : ℝ)) ^ (n + 1)) / (((n : ℝ) + 1) * p) := rfl
    by_cases hp : (p : ℝ) = 0
    · rw [haa, if_pos hp, hp]
      exact sum_div_zero n
    · rw [haa, if_neg hp]
      have hn : ((n : ℝ) + 1) * (p : ℝ) ≠ 0 := mul_ne_zero (by positivity) hp
      rw [eq_div_iff hn, mul_comm]
      exact sum_w_div n p
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.2 p.2.2
  rw [hm]
  calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (p : ℝ) ^ k *
        (1 - (p : ℝ)) ^ (n - k) * Real.exp (t / (1 + (k : ℝ)))
      ≤ ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)
          + (Real.exp t - 1) *
            ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) / (1 + (k : ℝ)))) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hk : (0 : ℝ) < 1 + (k : ℝ) := by positivity
        have hw : (0 : ℝ) ≤ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
          positivity
        have hy0 : (0 : ℝ) ≤ 1 / (1 + (k : ℝ)) := by positivity
        have hy1 : 1 / (1 + (k : ℝ)) ≤ 1 := by
          rw [div_le_one hk]
          linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        have hc := exp_chord t (1 / (1 + (k : ℝ))) hy0 hy1
        rw [mul_one_div] at hc
        calc (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * Real.exp (t / (1 + (k : ℝ)))
            ≤ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) *
              (1 + (Real.exp t - 1) * (1 / (1 + (k : ℝ)))) := mul_le_mul_of_nonneg_left hc hw
          _ = _ := by ring
    _ = 1 + (Real.exp t - 1) * a := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_w, ha]

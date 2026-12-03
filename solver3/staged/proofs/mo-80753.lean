import OMAStatements.S_mo_80753
import Mathlib

namespace OMA.S_mo_80753.Proof

open Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

theorem lemA (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ∃ y : ℚ_[p], y ^ (p + 1) = 1 + (p : ℚ_[p]) * x ^ (p + 1) := by
  set x' : ℤ_[p] := ⟨x, hx⟩ with hx'
  set F : Polynomial ℤ_[p] :=
    Polynomial.X ^ (p + 1) - Polynomial.C (1 + (p : ℤ_[p]) * x' ^ (p + 1)) with hF
  have hF1 : Polynomial.aeval (1 : ℤ_[p]) F = -((p : ℤ_[p]) * x' ^ (p + 1)) := by
    simp [hF]
  have hF2 : Polynomial.aeval (1 : ℤ_[p]) (Polynomial.derivative F) = ((p + 1 : ℕ) : ℤ_[p]) := by
    rw [hF, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_X_pow]
    simp
  have hn2 : ‖((p + 1 : ℕ) : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.2 (by simp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hn1 : ‖-((p : ℤ_[p]) * x' ^ (p + 1))‖ < 1 := by
    rw [norm_neg, norm_mul, norm_pow, PadicInt.norm_p]
    have h1 : ‖x'‖ ^ (p + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one x')
    have h2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have h3 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
    nlinarith [pow_nonneg (norm_nonneg x') (p + 1)]
  have hnorm : ‖Polynomial.aeval (1 : ℤ_[p]) F‖ <
      ‖Polynomial.aeval (1 : ℤ_[p]) (Polynomial.derivative F)‖ ^ 2 := by
    rw [hF1, hF2, hn2]
    simpa using hn1
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨(z : ℚ_[p]), ?_⟩
  have hz' : z ^ (p + 1) = 1 + (p : ℤ_[p]) * x' ^ (p + 1) := by
    have h := hz
    simp only [hF, map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C] at h
    exact sub_eq_zero.1 h
  have h3 : ((z ^ (p + 1) : ℤ_[p]) : ℚ_[p]) =
      ((1 + (p : ℤ_[p]) * x' ^ (p + 1) : ℤ_[p]) : ℚ_[p]) := congrArg _ hz'
  push_cast at h3
  exact h3

theorem lemB (x y : ℚ_[p]) (h : y ^ (p + 1) = 1 + (p : ℚ_[p]) * x ^ (p + 1)) : ‖x‖ ≤ 1 := by
  by_contra hcon
  have hv : x.valuation < 0 := by
    rw [Padic.norm_le_one_iff_val_nonneg] at hcon
    omega
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hv
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hw0 : (p : ℚ_[p]) * x ^ (p + 1) ≠ 0 := mul_ne_zero hp0 (pow_ne_zero _ hx0)
  have hwv : ((p : ℚ_[p]) * x ^ (p + 1)).valuation = 1 + ((p + 1 : ℕ) : ℤ) * x.valuation := by
    rw [Padic.valuation_mul hp0 (pow_ne_zero _ hx0), Padic.valuation_p, Padic.valuation_pow]
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  have hwneg : ((p : ℚ_[p]) * x ^ (p + 1)).valuation < 0 := by
    rw [hwv]
    push_cast
    nlinarith
  have hwn : ¬ ‖(p : ℚ_[p]) * x ^ (p + 1)‖ ≤ 1 := by
    rw [Padic.norm_le_one_iff_val_nonneg]
    omega
  have hne : ‖(1 : ℚ_[p])‖ ≠ ‖(p : ℚ_[p]) * x ^ (p + 1)‖ := by
    rw [norm_one]
    intro h1
    exact hwn h1.symm.le
  have hsum : ‖(1 : ℚ_[p]) + (p : ℚ_[p]) * x ^ (p + 1)‖ = ‖(p : ℚ_[p]) * x ^ (p + 1)‖ := by
    rw [Padic.add_eq_max_of_ne hne, norm_one]
    exact max_eq_right (le_of_lt (not_le.1 hwn))
  rw [← h] at hsum
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), norm_zero] at hsum
    exact hwn (by rw [← hsum]; norm_num)
  have hyp0 : y ^ (p + 1) ≠ 0 := pow_ne_zero _ hy0
  rw [Padic.norm_eq_zpow_neg_valuation hyp0, Padic.norm_eq_zpow_neg_valuation hw0] at hsum
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hinj := zpow_right_injective₀ (by linarith : (0 : ℝ) < p) hp1.ne' hsum
  rw [Padic.valuation_pow, hwv] at hinj
  push_cast at hinj
  have hd : ((p : ℤ) + 1) ∣ 1 := ⟨y.valuation - x.valuation, by linarith⟩
  have := Int.le_of_dvd one_pos hd
  omega

theorem fixQp (σ : ℚ_[p] ≃+* ℚ_[p]) (x : ℚ_[p]) : σ x = x := by
  have hpres : ∀ u : ℚ_[p], ‖u‖ ≤ 1 → ‖σ u‖ ≤ 1 := by
    intro u hu
    obtain ⟨y, hy⟩ := lemA u hu
    have h2 := congrArg σ hy
    simp only [map_pow, map_add, map_one, map_mul, map_natCast] at h2
    exact lemB _ _ h2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have key : ∀ n : ℕ, ‖σ x - x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    intro n
    obtain ⟨r, hr⟩ := Padic.rat_dense p x (ε := (p : ℝ) ^ (-(n : ℤ))) (zpow_pos hp0 _)
    have hu : ‖(x - r) / (p : ℚ_[p]) ^ n‖ ≤ 1 := by
      rw [norm_div, Padic.norm_p_pow, div_le_one (zpow_pos hp0 _)]
      exact hr.le
    have h2 := hpres _ hu
    rw [map_div₀, map_sub, map_pow, map_natCast, map_ratCast, norm_div, Padic.norm_p_pow,
      div_le_one (zpow_pos hp0 _)] at h2
    calc ‖σ x - x‖ = ‖(σ x - r) + ((r : ℚ_[p]) - x)‖ := by ring_nf
      _ ≤ max ‖σ x - r‖ ‖(r : ℚ_[p]) - x‖ := Padic.nonarchimedean _ _
      _ ≤ (p : ℝ) ^ (-(n : ℤ)) := max_le h2 (by rw [norm_sub_rev]; exact hr.le)
  have hlim : Tendsto (fun n : ℕ => (p : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ hp1)
    refine h3.congr (fun n => ?_)
    rw [zpow_neg, zpow_natCast, inv_pow]
  have h0 : ‖σ x - x‖ ≤ 0 := ge_of_tendsto' hlim key
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end OMA.S_mo_80753.Proof

open OMA.S_mo_80753.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_80753.main := by
  refine ⟨?_, ?_⟩
  · intro σ x
    have h : (σ : ℝ →+* ℝ) = RingHom.id ℝ := Subsingleton.elim _ _
    exact congrArg (fun f : ℝ →+* ℝ => f x) h
  · intro p _ σ x
    exact fixQp σ x

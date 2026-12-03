import OMAStatements.S_mo_382643
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_382643.main := by
  set f : ℕ × ℕ → ℝ := fun p => (1 / ((p.1 : ℝ) + 2)) ^ (p.2 + 2) with hf
  have hf0 : 0 ≤ f := fun p => by simp only [hf, Pi.zero_apply]; positivity
  have hin : ∀ m : ℕ, HasSum (fun n : ℕ => f (m, n)) (1 / (((m:ℝ) + 1) * ((m:ℝ) + 2))) := by
    intro m
    have hr : (1 / ((m:ℝ) + 2)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have h := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left ((1 / ((m:ℝ) + 2)) ^ 2)
    have e1 : (fun n : ℕ => f (m, n)) =
        fun i : ℕ => (1 / ((m:ℝ) + 2)) ^ 2 * (1 / ((m:ℝ) + 2)) ^ i := by
      funext n
      simp only [hf]
      rw [pow_add, mul_comm]
    have e3 : 1 - 1 / ((m:ℝ) + 2) = ((m:ℝ) + 1) / ((m:ℝ) + 2) := by
      field_simp
      ring
    have e2 : 1 / (((m:ℝ) + 1) * ((m:ℝ) + 2)) =
        (1 / ((m:ℝ) + 2)) ^ 2 * (1 - 1 / ((m:ℝ) + 2))⁻¹ := by
      rw [e3]
      field_simp
    rw [e1, e2]
    exact h
  have htel : HasSum (fun m : ℕ => 1 / (((m:ℝ) + 1) * ((m:ℝ) + 2))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity)]
    have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, 1 / (((m:ℝ) + 1) * ((m:ℝ) + 2))
        = 1 - 1 / ((N:ℝ) + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        field_simp
        ring
    simp_rw [hpart]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    simpa using this
  have hsum : Summable f := by
    rw [summable_prod_of_nonneg hf0]
    refine ⟨fun m => (hin m).summable, ?_⟩
    have : (fun m : ℕ => ∑' n, f (m, n)) = fun m : ℕ => 1 / (((m:ℝ) + 1) * ((m:ℝ) + 2)) := by
      funext m
      exact (hin m).tsum_eq
    rw [this]
    exact htel.summable
  have hone : HasSum f 1 := by
    have h1 := hsum.hasSum.prod_fiberwise hin
    rw [← h1.unique htel]
    exact hsum.hasSum
  have hswap : HasSum (fun p : ℕ × ℕ => f p.swap) 1 :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hone
  have hfib : ∀ n : ℕ, HasSum (fun m : ℕ => f (m, n)) (∑' m, f (m, n)) := by
    intro n
    exact (hswap.summable.prod_factor n).hasSum
  have hreal : HasSum (fun n : ℕ => ∑' m, f (m, n)) 1 := hswap.prod_fiberwise hfib
  have hz : ∀ n : ℕ, riemannZeta ((n : ℂ) + 2) - 1 = ((∑' m, f (m, n) : ℝ) : ℂ) := by
    intro n
    have h1 : riemannZeta ((n : ℂ) + 2) = ∑' j : ℕ, 1 / (j : ℂ) ^ (n + 2) := by
      have := zeta_nat_eq_tsum_of_gt_one (k := n + 2) (by omega)
      rw [← this]
      push_cast
      rfl
    have hs : Summable (fun j : ℕ => 1 / (j : ℝ) ^ (n + 2)) :=
      Real.summable_one_div_nat_pow.2 (by omega)
    have h2 : ∑' j : ℕ, 1 / (j : ℝ) ^ (n + 2) = 1 + ∑' m, f (m, n) := by
      rw [← hs.sum_add_tsum_nat_add 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hf]
      congr 1
      · simp
      · refine tsum_congr fun m => ?_
        push_cast
        rw [one_div_pow]
    have h3 : (∑' j : ℕ, 1 / (j : ℂ) ^ (n + 2)) = ((∑' j : ℕ, 1 / (j : ℝ) ^ (n + 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun j => ?_
      push_cast
      rfl
    rw [h1, h3, h2]
    push_cast
    ring
  simp_rw [hz]
  have h4 : HasSum (fun n : ℕ => ((∑' m, f (m, n) : ℝ) : ℂ)) ((1:ℝ):ℂ) :=
    Complex.hasSum_ofReal.2 hreal
  rwa [Complex.ofReal_one] at h4

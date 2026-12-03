import OMAStatements.S_arxiv_2411_01888
import Mathlib

namespace OMA.Aux241101888

lemma prodP (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, ((n : ℝ) + 1 / 2 - (i : ℝ)) = ∏ j ∈ Finset.range n, ((j : ℝ) + 1 / 2) := by
  refine Finset.prod_nbij' (fun i => n - i) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Nat.cast_sub hi.2]
    ring

lemma gammaG (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) = Real.sqrt Real.pi * ∏ j ∈ Finset.range n, ((j : ℝ) + 1 / 2) := by
  induction n with
  | zero =>
    have e : ((0 : ℕ) : ℝ) + 1 / 2 = 1 / 2 := by norm_num
    rw [e, Real.Gamma_one_half_eq, Finset.range_zero, Finset.prod_empty, mul_one]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 := by
      push_cast
      ring
    rw [e, Real.Gamma_add_one (by positivity), ih, Finset.prod_range_succ]
    ring

lemma B (m : ℕ) : (1 / 4 : ℝ) * (m.factorial : ℝ) ≤ Real.Gamma ((m : ℝ) + 1 + 1 / 2) ∧
    Real.Gamma ((m : ℝ) + 1 + 1 / 2) ≤ 2 * ((m + 1).factorial : ℝ) := by
  induction m with
  | zero =>
    have e : ((0 : ℕ) : ℝ) + 1 + 1 / 2 = 1 / 2 + 1 := by norm_num
    rw [e, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have h1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
      rwa [Real.sqrt_one] at h
    have h2 : Real.sqrt Real.pi ≤ 2 := by
      have h := Real.sqrt_le_sqrt Real.pi_le_four
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
      exact h
    constructor <;> simp <;> linarith
  | succ m ih =>
    have e : ((m + 1 : ℕ) : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 + 1 / 2) + 1 := by
      push_cast
      ring
    rw [e, Real.Gamma_add_one (by positivity)]
    obtain ⟨ih1, ih2⟩ := ih
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hpos : (0 : ℝ) ≤ (m : ℝ) + 1 + 1 / 2 := by positivity
    have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hf' : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
    have hf1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hf2 : ((m + 1 + 1).factorial : ℝ) = ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (m + 1)]
      push_cast
      ring
    have k1 := mul_le_mul_of_nonneg_left ih1 hpos
    have k2 := mul_le_mul_of_nonneg_left ih2 hpos
    constructor
    · rw [hf1]
      nlinarith
    · rw [hf2]
      nlinarith

end OMA.Aux241101888

open OMA.Aux241101888 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_01888.main := by
  have hfl : ∀ n : ℕ, ⌊(n : ℝ) + 1 / 2⌋₊ = n := by
    intro n
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  constructor
  · intro n hn k hk
    subst hk
    rw [hfl, gammaG, prodP]
  · rintro k (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
    · rw [Nat.floor_natCast, Nat.ceil_natCast]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hG : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
        push_cast
        exact Real.Gamma_nat_eq_factorial m
      have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      rw [hG]
      constructor <;> linarith
    · have hce : ⌈(n : ℝ) + 1 / 2⌉₊ = n + 1 := by
        rw [Nat.ceil_eq_iff (by omega)]
        constructor
        · simp
        · push_cast
          linarith
      rw [hfl, hce]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have e : ((m + 1 : ℕ) : ℝ) + 1 / 2 = (m : ℝ) + 1 + 1 / 2 := by
        push_cast
        ring
      rw [e]
      exact B m

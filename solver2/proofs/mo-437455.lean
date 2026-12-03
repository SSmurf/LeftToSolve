import OMAStatements.S_mo_437455
import Mathlib

namespace OMA.Aux437455

lemma log_bound (c : ℝ) (hc : 0 < c) : ∃ n : ℕ, 1 < n ∧ 2 * c * Real.log n ≤ n := by
  obtain ⟨n, hn⟩ := exists_nat_ge (16 * c^2 + 2)
  have hn2 : (2:ℝ) ≤ n := by nlinarith [sq_nonneg c]
  refine ⟨n, ?_, ?_⟩
  · have : 2 ≤ n := by exact_mod_cast hn2
    omega
  · have hn0 : (0:ℝ) < n := by linarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt n := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hn0
    have hss : s * s = n := by rw [hs]; exact Real.mul_self_sqrt hn0.le
    have h4 : 4 * c ≤ s := by
      by_contra h
      push Not at h
      have := mul_lt_mul'' h h hs0.le hs0.le
      nlinarith
    have hs1 : 1 ≤ s := by
      by_contra h
      push Not at h
      nlinarith
    have hlog : Real.log n = 2 * Real.log s := by
      rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
    have h1 := Real.log_le_sub_one_of_pos hs0
    rw [hlog]
    have h2 : 4 * c * Real.log s ≤ 4 * c * (s - 1) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 4 * c * (s - 1) ≤ s * (s - 1) :=
      mul_le_mul_of_nonneg_right h4 (by linarith)
    nlinarith

end OMA.Aux437455

open OMA.Aux437455 in
theorem OMA.solution : type_of% @OMA.S_mo_437455.main := by
  rintro ⟨c, hc, H⟩
  obtain ⟨n, hn1, hn⟩ := log_bound c hc
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  obtain ⟨f, hf⟩ : ∃ f : Finset (Finset (Fin n)),
    f = Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := ⟨_, rfl⟩
  obtain ⟨g, hcov, hle⟩ := H n hn1 (1/2) (by norm_num) (by norm_num) f
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1/2) / (c * Real.log n) := ⟨_, rfl⟩
  rw [← hq] at hle
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hnq : 1 ≤ n * q := by
    rw [hq, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have hR : (∑ A : Finset (Fin n), (if (f ∩ A.powerset).card = 0 then 0 else
      (1/2:ℝ) ^ A.card * (1 - 1/2) ^ (n - A.card))) < 1 := by
    have hone : ∑ A : Finset (Fin n), (1/2:ℝ)^n = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [← mul_pow]
      norm_num
    refine lt_of_lt_of_eq ?_ hone
    apply Finset.sum_lt_sum
    · intro A _
      split_ifs
      · positivity
      · have hA : A.card ≤ n := by simpa using Finset.card_le_univ A
        rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, ← pow_add, Nat.add_sub_cancel' hA]
    · refine ⟨∅, Finset.mem_univ _, ?_⟩
      have : (f ∩ (∅ : Finset (Fin n)).powerset).card = 0 := by
        rw [Finset.card_eq_zero, Finset.powerset_empty, Finset.eq_empty_iff_forall_notMem]
        intro B hB
        rw [Finset.mem_inter, Finset.mem_singleton] at hB
        obtain ⟨hBf, hB0⟩ := hB
        rw [hf, Finset.mem_image] at hBf
        obtain ⟨i, -, hi⟩ := hBf
        rw [hB0] at hi
        exact Finset.singleton_ne_empty i hi
      rw [if_pos this]
      positivity
  have hL : 1 ≤ ∑ B ∈ g, q ^ B.card := by
    by_cases he : ∅ ∈ g
    · have := Finset.single_le_sum (f := fun B : Finset (Fin n) => q ^ B.card)
        (fun B _ => pow_nonneg hq0 _) he
      simpa using this
    · have hsub : f ⊆ g := by
        intro A hA
        obtain ⟨B, hBg, hBA⟩ := hcov A hA
        rw [hf, Finset.mem_image] at hA
        obtain ⟨i, -, rfl⟩ := hA
        rcases Finset.subset_singleton_iff.mp hBA with h | h
        · rw [h] at hBg; exact absurd hBg he
        · rw [h] at hBg; exact hBg
      calc (1:ℝ) ≤ n * q := hnq
        _ = ∑ B ∈ f, q ^ B.card := by
            rw [hf, Finset.sum_image (fun i _ j _ h => Finset.singleton_injective h)]
            simp
        _ ≤ ∑ B ∈ g, q ^ B.card :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ => pow_nonneg hq0 _)
  have := lt_of_le_of_lt (le_trans hL hle) hR
  exact lt_irrefl _ this

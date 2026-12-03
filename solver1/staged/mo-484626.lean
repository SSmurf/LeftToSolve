import OMAStatements.S_mo_484626
import Mathlib

open OMA.S_mo_484626 in
theorem OMA.solution : type_of% @OMA.S_mo_484626.main := by
  intro x _ _ α hα ⟨C, hC, hinf⟩
  apply hinf
  have hsub : {q : ℚ | q ∈ Set.Ioo 0 1 ∧ fareyDist x q ≤ C / (q.den : ℝ) ^ α} ⊆
      (fun p : ℤ × ℕ => (p.1 : ℚ) / p.2) ''
        ((Finset.Icc (0 : ℤ) ⌊C⌋₊ ×ˢ Finset.range (⌊C⌋₊ + 1) : Finset (ℤ × ℕ)) :
          Set (ℤ × ℕ)) := by
    rintro q ⟨⟨hq0, hq1⟩, hq⟩
    have hdpos : 0 < q.den := q.den_pos
    have hbd : sSup {n | common x q n} + 1 ≤ q.den := by
      have h1 : sSup {n | common x q n} ≤ q.den - 1 := by
        apply csSup_le'
        intro n hn
        obtain ⟨_, a, _, b, _, hab, _, hqab⟩ := hn
        by_contra hlt
        exact hab q ⟨hq0.le, hq1.le, by omega⟩ hqab
      omega
    have hden1 : (1 : ℝ) ≤ q.den := by exact_mod_cast hdpos
    have hd0 : (0 : ℝ) < q.den := by linarith
    have hfd : 1 / (q.den : ℝ) ≤ fareyDist x q := by
      unfold fareyDist
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast hbd
    have h1 : 1 / (q.den : ℝ) ≤ C / (q.den : ℝ) ^ α := hfd.trans hq
    have hpow : (q.den : ℝ) ^ α = (q.den : ℝ) ^ (α - 1) * q.den := by
      rw [← Real.rpow_add_one hd0.ne']
      congr 1
      ring
    have h2 : (q.den : ℝ) ^ (α - 1) ≤ C := by
      rw [hpow, div_le_div_iff₀ hd0 (by positivity), one_mul] at h1
      exact le_of_mul_le_mul_right h1 hd0
    have h3 : (q.den : ℝ) ≤ (q.den : ℝ) ^ (α - 1) := by
      calc (q.den : ℝ) = (q.den : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (q.den : ℝ) ^ (α - 1) := Real.rpow_le_rpow_of_exponent_le hden1 (by linarith)
    have hdenC : q.den ≤ ⌊C⌋₊ := Nat.le_floor (by linarith)
    have hnum0 : 0 < q.num := Rat.num_pos.mpr hq0
    have hnum1 : q.num < q.den := Rat.num_lt_denom_iff.mpr hq1
    refine ⟨(q.num, q.den), ?_, ?_⟩
    · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
        Finset.mem_range]
      refine ⟨⟨hnum0.le, ?_⟩, by omega⟩
      have : (q.den : ℤ) ≤ (⌊C⌋₊ : ℤ) := by exact_mod_cast hdenC
      omega
    · exact Rat.num_div_den q
  exact ((Finset.finite_toSet _).image _).subset hsub

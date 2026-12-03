import OMAStatements.S_mo_13472
import Mathlib

open NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_13472.main := by
  intro K _ _ a _ hroot n
  have hfin : ∀ d : ℕ, 0 < d →
      {p : ℕ | p.Prime ∧ (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) a) ^ d = 1}.Finite := by
    intro d hd
    have hne : a ^ d - 1 ≠ 0 := sub_ne_zero.2 (hroot d hd)
    have hN : Algebra.norm ℤ (a ^ d - 1) ≠ 0 := Algebra.norm_ne_zero_iff.2 hne
    refine Set.Finite.subset (Finset.range ((Algebra.norm ℤ (a ^ d - 1)).natAbs + 1)).finite_toSet ?_
    rintro p ⟨hp, hpd⟩
    rw [← map_pow, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton] at hpd
    obtain ⟨y, hy⟩ := hpd
    have h1 : Algebra.norm ℤ (a ^ d - 1) = (p : ℤ) ^ Module.finrank ℤ (𝓞 K) * Algebra.norm ℤ y := by
      rw [hy, map_mul]
      congr 1
      have : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
      rw [this, Algebra.norm_algebraMap]
    have hpos : 0 < Module.finrank ℤ (𝓞 K) := Module.finrank_pos
    have h2 : (p : ℤ) ∣ Algebra.norm ℤ (a ^ d - 1) := by
      rw [h1]
      exact Dvd.dvd.mul_right (dvd_pow_self _ hpos.ne') _
    have h3 : p ∣ (Algebra.norm ℤ (a ^ d - 1)).natAbs := Int.natCast_dvd.1 h2
    have h4 := Nat.le_of_dvd (Int.natAbs_pos.2 hN) h3
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  have hsub : {p : ℕ | p.Prime ∧ ∃ d : ℕ, 0 < d ∧ d ≤ n ∧
        (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) a) ^ d = 1} ⊆
      ⋃ d ∈ Finset.Icc 1 n,
        {p : ℕ | p.Prime ∧ (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) a) ^ d = 1} := by
    rintro p ⟨hp, d, hd0, hdn, hd⟩
    simp only [Set.mem_iUnion]
    exact ⟨d, Finset.mem_Icc.2 ⟨hd0, hdn⟩, hp, hd⟩
  refine Set.Finite.subset ?_ hsub
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun d hd =>
    hfin d (Finset.mem_Icc.1 hd).1

import OMAStatements.S_mo_258016
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258016.main := by
  intro k x y h
  classical
  have hne : ∀ i, y i - x i ≠ 0 := by
    intro i h0
    have h1 := h {i}
    simp [h0] at h1
  have hall : ∀ S : Finset (Fin k),
      S.card ≤ (S.biUnion fun i => (y i - x i).natAbs.primeFactors).card := by
    intro S
    refine (h S).trans (Finset.card_le_card fun q hq => ?_)
    rw [Nat.mem_primeFactors] at hq
    obtain ⟨hqp, hqd, -⟩ := hq
    have hqz : (q : ℤ) ∣ ∏ i ∈ S, (y i - x i) := Int.natCast_dvd.mpr hqd
    obtain ⟨i, hi, hdi⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff_prime_int.mp hqp) _).mp hqz
    refine Finset.mem_biUnion.mpr ⟨i, hi, Nat.mem_primeFactors.mpr ⟨hqp, Int.natCast_dvd.mp hdi, ?_⟩⟩
    exact Int.natAbs_ne_zero.mpr (hne i)
  obtain ⟨p, pinj, hp⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i => (y i - x i).natAbs.primeFactors)).mp hall
  have hpp : ∀ i, (p i).Prime := fun i => (Nat.mem_primeFactors.mp (hp i)).1
  have hpd : ∀ i, ((p i : ℕ) : ℤ) ∣ y i - x i :=
    fun i => Int.natCast_dvd.mpr (Nat.mem_primeFactors.mp (hp i)).2.1
  obtain ⟨N, hN⟩ := Nat.chineseRemainderOfFinset (fun i => ((-x i) % (p i : ℤ)).toNat) p
    Finset.univ (fun i _ => (hpp i).ne_zero)
    (fun i _ j _ hij => (Nat.coprime_primes (hpp i) (hpp j)).mpr (fun e => hij (pinj e)))
  refine ⟨(N : ℤ), fun i => ?_⟩
  have hp0 : ((p i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (hpp i).ne_zero
  have h1 : (N : ℤ) ≡ (((-x i) % (p i : ℤ)).toNat : ℤ) [ZMOD (p i : ℤ)] :=
    (Int.natCast_modEq_iff).mpr (hN i (Finset.mem_univ i))
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)] at h1
  have h2 : (N : ℤ) ≡ -x i [ZMOD (p i : ℤ)] := h1.trans (Int.mod_modEq _ _)
  have d1 : ((p i : ℕ) : ℤ) ∣ (N : ℤ) + x i := by
    have h3 := h2.dvd
    have e : (N : ℤ) + x i = -(-x i - N) := by ring
    rw [e]
    exact (dvd_neg).mpr h3
  have d2 : ((p i : ℕ) : ℤ) ∣ (N : ℤ) + y i := by
    have e : (N : ℤ) + y i = ((N : ℤ) + x i) + (y i - x i) := by ring
    rw [e]
    exact dvd_add d1 (hpd i)
  have hdvd : p i ∣ Int.gcd ((N : ℤ) + x i) ((N : ℤ) + y i) := Int.dvd_gcd d1 d2
  have hg0 : Int.gcd ((N : ℤ) + x i) ((N : ℤ) + y i) ≠ 0 := by
    intro hg
    rw [Int.gcd_eq_zero_iff] at hg
    exact hne i (by linarith [hg.1, hg.2])
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hdvd
  have h2le := (hpp i).two_le
  omega

import Mathlib
import FormalConjectures.ErdosProblems.«1052»
set_option maxHeartbeats 40000

-- ANC R Erdos1052.erdos_1052.R1
section

-- Reduction Erdos1052.erdos_1052.R1 of Erdős Problem 1052
-- Credit: @adammcarter
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Notation: a unitary perfect N is written 2^m * s with s odd (s = N / 2^m, m the 2-adic
-- valuation), and sigma*(N) = 2 * N, where sigma* is the sum of all unitary divisors.
--
-- PROVED BELOW, no hypothesis needed (M. V. Subbarao and L. J. Warren, "Unitary perfect
-- numbers", Canad. Math. Bull. 9 (1966), 147-153):
--   * sum_udiv_eq_prod: sigma*(N) is the product of (1 + p^a) over the prime powers p^a || N;
--   * finite_card_primeFactors (their Theorem 4): for each k only finitely many unitary
--     perfect numbers have exactly k distinct primes;
--   * card_primeFactors_le (from their Lemma 1 (3.2)): N has at most m + 2 distinct primes.
-- Together these show that the target is equivalent to "m is bounded".  The two hypotheses
-- split that statement according to whether the odd part s is squarefree.
--
-- H1 (KNOWN, published): S. W. Graham, "Unitary perfect numbers with squarefree odd part",
--    Fibonacci Quart. 27 (1989), no. 4, 317-322.  Theorem on p. 317, transcribed from the
--    scanned paper with symbols retyped: if 2^m s is a unitary perfect number and s is
--    squarefree, then either m = 1 and s = 3, m = 2 and s = 3*5, or m = 6 and s = 3*5*7*13.
--    (There s denotes an odd squarefree number.)  These are 6, 60 and 87360.  The case m = 0,
--    odd n, is covered by Subbarao-Warren Theorem 1: there is no odd unitary perfect number.
--    The other two known examples, 90 = 2 * 3^2 * 5 and Wall's 2^18 * 3 * 5^4 * 7 * ..., have
--    a non-squarefree odd part.
-- H2 (OPEN, the core of the problem): m is bounded over the unitary perfect numbers whose odd
--    part is not squarefree.  It follows from the target, and with H1 it gives the target, so
--    it carries all of the remaining difficulty; no proof is known.

namespace OMA.R_Erdos1052_erdos_1052_R1

-- Graham 1989: a unitary perfect number with squarefree odd part is 6, 60 or 87360.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Squarefree (n / 2 ^ padicValNat 2 n) →
    n = 6 ∨ n = 60 ∨ n = 87360

-- The 2-adic valuation is bounded over unitary perfect numbers with non-squarefree odd part.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

-- For every k and every real r there are only finitely many k-element sets T of positive
-- naturals with prod over q in T of (1 + 1/q) equal to r.
theorem finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne with hm
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q hq => by positivity) (fun q hq => ?_)
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hpos q hq
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset (Set.finite_empty) ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q hq => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

-- Subbarao-Warren 1966, Theorem 4: for each fixed k, only finitely many unitary perfect
-- numbers have exactly k distinct prime factors.
theorem finite_card_primeFactors (k : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  refine ((finite_finsets_prod_one_add_inv k 2).image (fun T => ∏ q ∈ T, q)).subset ?_
  rintro n ⟨h, hk⟩
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  have hn0 : n ≠ 0 := hpos.ne'
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
    intro p hp p' hp' heq
    have e1 := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    have e2 := Nat.primeFactors_prime_pow (hexp p' hp').ne' (Nat.prime_of_mem_primeFactors hp')
    simp only at heq
    rw [heq, e2] at e1
    exact (Finset.singleton_inj.mp e1).symm
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := prod_primeFactors_pow_self hn0
  have hR : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) = n := by exact_mod_cast hself
  have hS : ∏ p ∈ n.primeFactors, ((1 : ℝ) + (p : ℝ) ^ n.factorization p) = 2 * n := by
    rw [sum_udiv_eq_prod hn0] at hs
    exact_mod_cast hs
  have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hk]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have : ∀ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℝ)⁻¹) =
        ((1 : ℝ) + (p : ℝ) ^ n.factorization p) / ((p : ℝ) ^ n.factorization p) := by
      intro p hp
      have : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl this, Finset.prod_div_distrib, hS, hR]
    field_simp
  · show ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n
    rw [Finset.prod_image hinj, hself]

-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

-- A unitary perfect n has at most v_2(n) + 1 odd prime factors.
theorem card_odd_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := h.2
  have h1 := prod_eq_two_mul h
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  omega

-- Subbarao-Warren 1966, from Lemma 1 (3.2): a unitary perfect n has at most v_2(n) + 2
-- distinct prime factors.
theorem card_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  have hT := card_odd_primeFactors_le h
  have hsub : n.primeFactors ⊆ insert 2 (n.primeFactors.filter (fun p => p ≠ 2)) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, h2⟩)
  calc n.primeFactors.card
      ≤ (insert 2 (n.primeFactors.filter (fun p => p ≠ 2))).card := Finset.card_le_card hsub
    _ ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card + 1 := Finset.card_insert_le _ _
    _ ≤ padicValNat 2 n + 2 := by omega
end OMA.R_Erdos1052_erdos_1052_R1
end

-- ANC R Erdos1052.erdos_1052.R1.H2.R2
section

/-!
# 2-adic residue class and quadratic-reciprocity reduction of Erdos 1052 R1.H2

We reduce `OMA.R_Erdos1052_erdos_1052_R1.H2` (bounding `padicValNat 2 n` over unitary perfect
numbers whose odd part is not squarefree) by proving unconditionally inside `main`:

1. Subbarao-Warren Theorem 1: every unitary perfect number is even (`1 ≤ padicValNat 2 n`).
2. Splitting `a = padicValNat 2 n` into the three arithmetic classes `Odd a`, `a % 4 = 2`, and
   `4 ∣ a` yields distinct forced prime divisors and quadratic-reciprocity congruence constraints
   on every prime factor `q ∣ 2 ^ a + 1`:
   - `Odd a`: `3 ∣ n` and every prime `q ∣ 2 ^ a + 1` satisfies `q % 8 = 1 ∨ q % 8 = 3`
     (since `-2` is a square modulo `q`).
   - `a % 4 = 2`: `5 ∣ n` and every prime `q ∣ 2 ^ a + 1` satisfies `q % 4 = 1`
     (since `-1` is a square modulo `q`).
   - `4 ∣ a`: `1 ≤ a`, `¬ 3 ∣ 2 ^ a + 1`, `¬ 5 ∣ 2 ^ a + 1`, and every prime `q ∣ 2 ^ a + 1`
     satisfies `q % 8 = 1` (since both `-1` and `2` are squares modulo `q`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1

/-- Odd 2-adic exponent branch: 3 divides n and every prime dividing 2^a + 1 is 1 or 3 mod 8. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    padicValNat 2 n ≤ A

/-- 2 mod 4 2-adic exponent branch: 5 divides n and every prime dividing 2^a + 1 is 1 mod 4. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    padicValNat 2 n ≤ A

/-- 0 mod 4 2-adic exponent branch: a >= 4, neither 3 nor 5 divides 2^a + 1, and every prime
dividing 2^a + 1 is 1 mod 8. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    padicValNat 2 n ≤ A

lemma two_dvd_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  by_contra h0
  have hv0 : padicValNat 2 n = 0 := by omega
  have hpos : 0 < n := hn.2
  have hnot2 : ¬ 2 ∣ n := by
    intro hd
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hge : 1 ≤ padicValNat 2 n := (padicValNat_dvd_iff_le hpos.ne').mp (by simpa using hd)
    omega
  have hnotmem : 2 ∉ n.primeFactors := fun hm => hnot2 (Nat.dvd_of_mem_primeFactors hm)
  have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hp h2
    exact hnotmem (h2 ▸ hp)
  have hcard : n.primeFactors.card ≤ 1 := by
    have := card_odd_primeFactors_le hn
    rw [hfilt, hv0] at this
    exact this
  have hbal := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hpos.ne'
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
  rcases hcases with hc0 | hc1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
    rw [hemp, Finset.prod_empty] at hbal hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    rw [hp, Finset.prod_singleton] at hbal hself
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

lemma two_pow_add_one_dvd_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
  have hpos : 0 < n := hn.2
  have hv : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  have h2dvd : 2 ∣ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := (padicValNat_dvd_iff_le hpos.ne').mpr hv
    simpa using this
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hbal, add_comm, ← hfac]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem

lemma prime_ne_two_of_dvd_two_pow_add_one {a q : ℕ} (ha : 1 ≤ a) (hd : q ∣ 2 ^ a + 1) :
    q ≠ 2 := by
  rintro rfl
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hd
  omega

lemma prime_dvd_two_pow_odd_add_one {a q : ℕ} (hq : q.Prime) (ha : Odd a)
    (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := ha
  have hq2 : q ≠ 2 := prime_ne_two_of_dvd_two_pow_add_one (by omega) hd
  have hz : (2 : ZMod q) ^ (2 * k + 1) + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ (2 * k + 1) + 1) q).mpr hd
    simpa using this
  have hsq : IsSquare (-2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
    linear_combination (-2 : ZMod q) * hz
  exact (ZMod.exists_sq_eq_neg_two_iff hq2).mp hsq

lemma prime_dvd_two_pow_even_add_one_mod_four {a q : ℕ} (hq : q.Prime) (ha : 2 ∣ a) (ha1 : 1 ≤ a)
    (hd : q ∣ 2 ^ a + 1) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := ha
  have hq2 : q ≠ 2 := prime_ne_two_of_dvd_two_pow_add_one ha1 hd
  have hz : (2 : ZMod q) ^ (2 * k) + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ (2 * k) + 1) q).mpr hd
    simpa using this
  have hsq : IsSquare (-1 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ k, ?_⟩
    have hpow : (2 : ZMod q) ^ k * (2 : ZMod q) ^ k = (2 : ZMod q) ^ (2 * k) := by
      rw [← pow_add, two_mul]
    linear_combination hpow - hz
  have hne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq
  have hodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  omega

lemma prime_dvd_two_pow_four_dvd_add_one {a q : ℕ} (hq : q.Prime) (ha : 4 ∣ a) (ha1 : 1 ≤ a)
    (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hmod4 : q % 4 = 1 := prime_dvd_two_pow_even_add_one_mod_four hq
    (dvd_trans (by decide : 2 ∣ 4) ha) ha1 hd
  obtain ⟨k, rfl⟩ := ha
  have hq2 : q ≠ 2 := prime_ne_two_of_dvd_two_pow_add_one ha1 hd
  have hz : (2 : ZMod q) ^ (4 * k) + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ (4 * k) + 1) q).mpr hd
    simpa using this
  let x : ZMod q := (2 : ZMod q) ^ k
  have hx4 : x ^ 4 = -1 := by
    have : x ^ 4 = (2 : ZMod q) ^ (4 * k) := by
      dsimp [x]
      rw [← pow_mul, mul_comm]
    linear_combination this + hz
  have hsq2 : IsSquare (2 : ZMod q) := by
    refine ⟨x - x ^ 3, ?_⟩
    calc
      (2 : ZMod q) = -2 * (-1) + x ^ 2 * (-1 + 1) := by ring
      _ = -2 * x ^ 4 + x ^ 2 * (x ^ 4 + 1) := by rw [hx4]
      _ = (x - x ^ 3) * (x - x ^ 3) := by ring
  have hmod8 : q % 8 = 1 ∨ q % 8 = 7 := (ZMod.exists_sq_eq_two_iff hq2).mp hsq2
  omega

lemma three_dvd_two_pow_odd_add_one {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have h4 : ∀ j : ℕ, (2 ^ 2) ^ j % 3 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have hmod : (2 ^ (2 * k + 1) + 1) % 3 = 0 := by
    rw [pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, h4 k]
  exact Nat.dvd_of_mod_eq_zero hmod

lemma five_dvd_two_pow_two_mod_four_add_one {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have h16 : ∀ j : ℕ, (2 ^ 4) ^ j % 5 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have hsplit : a = 4 * (a / 4) + 2 := by omega
  have hmod : (2 ^ a + 1) % 5 = 0 := by
    rw [hsplit, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, h16 (a / 4)]
    norm_num
  exact Nat.dvd_of_mod_eq_zero hmod

lemma not_three_dvd_two_pow_four_dvd_add_one {a : ℕ} (ha : 4 ∣ a) : ¬ 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have h16 : ∀ j : ℕ, (2 ^ 4) ^ j % 3 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  intro hd
  have hmod : (2 ^ (4 * k) + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [pow_mul, Nat.add_mod, h16 k] at hmod
  norm_num at hmod

lemma not_five_dvd_two_pow_four_dvd_add_one {a : ℕ} (ha : 4 ∣ a) : ¬ 5 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have h16 : ∀ j : ℕ, (2 ^ 4) ^ j % 5 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  intro hd
  have hmod : (2 ^ (4 * k) + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [pow_mul, Nat.add_mod, h16 k] at hmod
  norm_num at hmod
end OMA.R_Erdos1052_erdos_1052_R1_H2_R2
end

-- BEGIN Erdos1052.erdos_1052.R1.H2.R2.H3.R3
section

/-!
# Odd abundancy bound 32/17, Fermat-type prime support, and large prime witness for R1.H2.R2.H3

We reduce `Erdos1052.erdos_1052.R1.H2.R2.H3` (`4 ∣ a` branch) into four steps:
- `H1`: exact rational abundancy factorization isolating `2 ^ a` together with the pinching
  lower bound `(32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ (-e_p))` (since `4 ≤ a`).
- `H2`: `(2 ^ a + 1).primeFactors` is a nonempty subset of `n.primeFactors.erase 2` of size at
  most `padicValNat 2 n + 1`.
- `H3`: `n.primeFactors.card ≤ padicValNat 2 n + 2` and existence of a prime
  `q ∈ n.primeFactors.erase 2` with `17 ≤ q` and `q ∣ 2 ^ a + 1`.
- `H4`: uniform bound `padicValNat 2 n ≤ A` given these invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3

/-- Exact rational abundancy factorization isolating `2 ^ a` and odd-part lower bound `32 / 17`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)

/-- Nonemptiness, containment in `n.primeFactors.erase 2`, and cardinality cap for the prime
factors of `2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
    (2 ^ padicValNat 2 n + 1).primeFactors.Nonempty ∧
    (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ padicValNat 2 n + 1

/-- Total prime-factor count bound `n.primeFactors.card ≤ a + 2` and existence of an odd prime
factor `q ≥ 17` of `n` dividing `2 ^ a + 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors.Nonempty →
    n.primeFactors.card ≤ padicValNat 2 n + 2 ∧
    ∃ q ∈ n.primeFactors.erase 2, 17 ≤ q ∧ q ∣ 2 ^ padicValNat 2 n + 1

/-- Uniform bound on `padicValNat 2 n` in the `0 mod 4` branch given the `32 / 17` odd abundancy
lower bound, prime-support embedding of `2 ^ a + 1`, and existence of a `q ≥ 17` prime divisor. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (∃ q ∈ n.primeFactors.erase 2, 17 ≤ q ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3
end
-- STEP Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H1
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H1
-- STEP Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H2
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H2
-- STEP Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H3
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H3
-- END Erdos1052.erdos_1052.R1.H2.R2.H3.R3

-- BEGIN Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H4.R1
section

/-!
# Evenness and the factor `2 ^ a + 1` as premises (`Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H4.R1`)

`H1` is a lemma about every unitary perfect number `n`, with `a = padicValNat 2 n`: `n` is even
(`0 < a`), and `2 ^ a + 1` divides the odd part `n / 2 ^ a`. Both follow from the balance equation
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`: an odd `n` would make the product
divisible by `2 ^ (number of prime factors)`, and for even `n` the odd factor `1 + 2 ^ a` divides
`2 ^ (a + 1) * (n / 2 ^ a)`.

`H2` is the step `R1.H2.R2.H3.R3.H4` with these two facts as additional premises on `n`.
`main` discharges the premises from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R1

/-- Every unitary perfect number is even and `2 ^ a + 1` divides its odd part. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

/-- The step with evenness and the divisibility as premises. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (∃ q ∈ n.primeFactors.erase 2, 17 ≤ q ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R1
end
-- STEP Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H4.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H4.R1.H1
-- END Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H4.R1

-- BEGIN Erdos1052.erdos_1052.R1.H2.R3
section

/-!
# Odd-Prime Cardinality Decomposition for Non-Squarefree Unitary Perfect Numbers

We reduce step `H2` of `Erdos1052.erdos_1052.R1` (uniform boundedness of `padicValNat 2 n` over
unitary perfect numbers with non-squarefree odd part) along the Subbarao–Warren (1966) and
Goto (2007) framework:

1. Without extra hypotheses, we prove:
   - Subbarao–Warren Theorem 1 (`one_le_padicValNat_two`): every unitary perfect number is even
     (`1 ≤ padicValNat 2 n`).
   - Non-squarefree odd-core extraction (`exists_odd_repeated_prime`): if `n / 2 ^ padicValNat 2 n`
     is not squarefree, some odd prime `p ≠ 2` satisfies `2 ≤ n.factorization p`.
   - Two-separated unitary balance (`odd_balance_eq`): separating the `2`-primary component from
     `OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul` yields
     `(1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e_p) = 2 ^ (a + 1) * ∏ p ∈ P, p ^ e_p`
     for `P = n.primeFactors.erase 2` and `a = padicValNat 2 n`.
2. This decomposes the problem into two independent statements:
   - `H1` (known, Subbarao–Warren 1966 / Goto 2007): unitary perfect numbers are bounded in terms
     of the number `(n.primeFactors.erase 2).card` of their distinct odd prime factors.
   - `H2` (open core): `(n.primeFactors.erase 2).card` is uniformly bounded across unitary perfect
     numbers possessing a repeated odd prime factor under the normalized balance equation.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3

/-- Known (Subbarao–Warren 1966 / Goto 2007): a unitary perfect number is bounded by a function of
the number of its distinct odd prime factors. -/
def H1 : Prop :=
  ∃ F : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n → n ≤ F (n.primeFactors.erase 2).card

/-- Open core: the number of distinct odd prime factors is uniformly bounded over unitary perfect
numbers with at least one repeated odd prime factor. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
    (n.primeFactors.erase 2).card ≤ K

/-- Subbarao–Warren (1966), Theorem 1: every unitary perfect number is even. -/
theorem one_le_padicValNat_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  by_contra hlt
  have ha0 : padicValNat 2 n = 0 := by omega
  have hpos : 0 < n := h.2
  have hn0 : n ≠ 0 := hpos.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot2 : ¬ 2 ∣ n := by
    rcases (padicValNat.eq_zero_iff (p := 2) (n := n)).mp ha0 with h21 | h0 | hnd
    · norm_num at h21
    · exact absurd h0 hn0
    · exact hnd
  have h2notmem : 2 ∉ n.primeFactors := fun hm => hnot2 (Nat.dvd_of_mem_primeFactors hm)
  have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    rintro hp rfl
    exact h2notmem hp
  have hcard : n.primeFactors.card ≤ 1 := by
    have hc := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h
    rw [hfilt, ha0] at hc
    exact hc
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  interval_cases hkc : n.primeFactors.card
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hkc
    rw [hemp, Finset.prod_empty] at hbal
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hkc
    have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hbal hself
    have hn1 : n = 1 := by omega
    subst hn1
    simp at hkc

/-- If the odd part `n / 2 ^ padicValNat 2 n` is not squarefree, some odd prime divides `n` to at
least the second power. -/
theorem exists_odd_repeated_prime {n : ℕ} (hn0 : n ≠ 0)
    (hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p := by
  set m := n / 2 ^ padicValNat 2 n
  have hdvd2 : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hmul : n = 2 ^ padicValNat 2 n * m := (Nat.mul_div_cancel' hdvd2).symm
  rw [Nat.squarefree_iff_prime_squarefree, not_forall] at hnsq
  obtain ⟨p, hp_neg⟩ := hnsq
  rw [Classical.not_imp, Classical.not_not] at hp_neg
  obtain ⟨hp, hppm⟩ := hp_neg
  have hp2n : p ^ 2 ∣ n := by
    have hp2m : p ^ 2 ∣ m := by simpa [sq] using hppm
    exact hp2m.trans ⟨2 ^ padicValNat 2 n, by linarith⟩
  have hle : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hp2n
  have hpne2 : p ≠ 2 := by
    rintro rfl
    have h2m : 2 ∣ m := dvd_of_mul_left_dvd hppm
    obtain ⟨k, hk⟩ := h2m
    have hpow : 2 ^ (padicValNat 2 n + 1) ∣ n := ⟨k, by
      calc
        n = 2 ^ padicValNat 2 n * m := hmul
        _ = 2 ^ padicValNat 2 n * (2 * k) := by rw [hk]
        _ = 2 ^ (padicValNat 2 n + 1) * k := by rw [pow_succ]; ring⟩
    have hle2 : padicValNat 2 n + 1 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hpow
    rw [Nat.factorization_def n Nat.prime_two] at hle2
    omega
  exact ⟨p, hp, hpne2, hle⟩

/-- Separating the prime `2` from the unitary divisor product gives the normalized odd-prime
balance equation. -/
theorem odd_balance_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2dvd : 2 ∣ n :=
    (pow_dvd_pow 2 ha1).trans (pow_padicValNat_dvd (p := 2) (n := n))
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hf2] at hbal
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem, hf2] at hself
  calc
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
        = 2 * n := hbal
    _ = 2 * (2 ^ padicValNat 2 n * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by
          rw [hself]
    _ = 2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
          rw [pow_succ]; ring
end OMA.R_Erdos1052_erdos_1052_R1_H2_R3
end
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H1
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H1
-- END Erdos1052.erdos_1052.R1.H2.R3

-- BEGIN Erdos1052.erdos_1052.R1.H2.R3.H2.R1
section

/-!
# 2-Adic Valuation Budget Decomposition for `Erdos1052.erdos_1052.R1.H2.R3.H2`

We decompose the odd-prime cardinality bound `OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H2`
via the exact 2-adic valuation budget of the unitary balance equation:

1. `H1`: every odd prime power `p^e` with `Even e ∨ p % 4 = 1` contributes
   `(1 + p^e).factorization 2 = 1`.
2. `H2`: taking `.factorization 2` across `(1 + 2^a) ∏ (1 + p^{e_p}) = 2^{a+1} ∏ p^{e_p}`
   yields the exact additive identity `∑_{p ∈ P} (1 + p^{e_p}).factorization 2 = a + 1`.
3. `H3`: uniform boundedness of `|n.primeFactors.erase 2|` given the 2-adic unit-cost
   law and additive 2-adic budget equation.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1

open Finset
open scoped BigOperators

/-- Unit 2-adic valuation of `1 + p^e` when `e` is even or `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

/-- Additive 2-adic valuation budget across the odd prime factors. -/
def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ) (e : ℕ → ℕ),
    1 ≤ a → (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    (1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e p) = 2 ^ (a + 1) * ∏ p ∈ P, p ^ e p →
    ∑ p ∈ P, (1 + p ^ e p).factorization 2 = a + 1

/-- Odd-prime count bound equipped with the 2-adic valuation budget and unit-valuation law. -/
def H3 : Prop :=
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 →
    (n.primeFactors.erase 2).card ≤ K

lemma odd_prime_mem_erase_two {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    p.Prime ∧ p ≠ 2 :=
  ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), (Finset.mem_erase.mp hp).1⟩
end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1
end
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H1
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H2
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H2
-- END Erdos1052.erdos_1052.R1.H2.R3.H2.R1

-- BEGIN Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1
section

/-!
Each odd prime p gives an even 1 + p^e, so the sum of the 2-adic valuations of the
factors 1 + p^e over a set of odd primes is at least its cardinality (H1). With the step's own 2-adic
balance (that sum equals v2(n) + 1) the number of odd prime factors is at most v2(n) + 1, so it is bounded
as soon as v2(n) is bounded for unitary perfect numbers with a repeated odd prime (H2).
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    P.card ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 2

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) → padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1
end
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H1
-- END Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1

-- BEGIN Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R1
section

/-!
# Evenness and the factor `2 ^ a + 1` as premises (`Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R1`)

`H1` is a lemma about every unitary perfect number `n`, with `a = padicValNat 2 n`: `n` is even
(`0 < a`), and `2 ^ a + 1` divides the odd part `n / 2 ^ a`. Both follow from the balance equation
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`: an odd `n` would make the product
divisible by `2 ^ (number of prime factors)`, and for even `n` the odd factor `1 + 2 ^ a` divides
`2 ^ (a + 1) * (n / 2 ^ a)`.

`H2` is the step `R1.H2.R3.H2.R1.H3.R1.H2` with these two facts as additional premises on `n`.
`main` discharges the premises from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R1

/-- Every unitary perfect number is even and `2 ^ a + 1` divides its odd part. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

/-- The step with evenness and the divisibility as premises. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) → padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R1
end
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R1.H1
-- END Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R1

-- BEGIN Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R2
section

/-!
# Auxiliary Structural Decomposition (`R2`) for `Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3`
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2

open Finset
open scoped BigOperators

/-- First unconditional structural invariant (`H1`). -/
def H1 : Prop :=
  ∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

/-- Second unconditional structural invariant (`H2`). -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Target bound equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
  (1 + p ^ e).factorization 2 = 1) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  1 ≤ padicValNat 2 n →
  (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
  (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
  2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
  ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
  padicValNat 2 n + 1 →
  (n.primeFactors.erase 2).card ≤ K
end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2
end
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R2.H1
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R2.H1
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R2.H2
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R2.H2
-- END Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R2

-- BEGIN Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R2.H3.R1
section

-- Reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R2.H3.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2_H3_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
  (1 + p ^ e).factorization 2 = 1) →
  ∃ K : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  1 ≤ padicValNat 2 n →
  (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
  (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
  2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
  ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
  padicValNat 2 n + 1 →
  (n.primeFactors.erase 2).card ≤ K
end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2_H3_R1
end
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R2.H3.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2_H3_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R2.H3.R1.H1
-- END Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R2.H3.R1

-- BEGIN Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R3
section

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3`
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3

open Finset
open scoped BigOperators

/-- First unconditional structural invariant (`H1`). -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Second unconditional structural invariant (`H2`). -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Target bound equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
  (1 + p ^ e).factorization 2 = 1) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  1 ≤ padicValNat 2 n →
  (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
  (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
  2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
  ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
  padicValNat 2 n + 1 →
  (n.primeFactors.erase 2).card ≤ K
end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3
end
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R3.H1
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R3.H1
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R3.H2
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R3.H2
-- END Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R3

-- BEGIN Erdos1052.erdos_1052.R1.H2.R3.H2.R2
section

/-!
# Modulo-3 Cyclotomic Dichotomy and 3-Adic Prime-Class Control for `Erdos1052.R1.H2.R3.H2`

We reduce `OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H2` via 3-adic valuation analysis
on the odd prime factors `P = n.primeFactors.erase 2`:

1. `H1`: modulo-3 divisibility dichotomy (`3 ∣ 1 + p^e` when `p % 3 = 2 ∧ Odd e`,
   and `¬ 3 ∣ 1 + p^e` when `p % 3 = 1` or `p % 3 = 2 ∧ Even e`).
2. `H2`: the number of primes `p ∈ P` with `p % 3 = 2` and `Odd (e p)` is bounded
   above by `(∏ p ∈ P, (1 + p ^ e p)).factorization 3`.
3. `H3`: boundedness of `|n.primeFactors.erase 2|` given the modulo-3 cyclotomic
   dichotomy and 3-adic class bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2

open Finset
open scoped BigOperators

/-- Modulo-3 cyclotomic divisibility dichotomy for `1 + p^e`. -/
def H1 : Prop :=
  ∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

/-- Cardinality bound on the `(p ≡ 2 mod 3, Odd e_p)` prime class via `.factorization 3`. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Odd-prime count bound equipped with modulo-3 dichotomy and 3-adic prime-class cap. -/
def H3 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
    ((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization 3 →
    (n.primeFactors.erase 2).card ≤ K
end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2
end
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H1
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H1
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H2
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H2
-- END Erdos1052.erdos_1052.R1.H2.R3.H2.R2

-- BEGIN Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1
section

/-!
A unitary perfect n has at most v2(n) + 1 odd prime factors: each odd prime power p^e makes
1 + p^e even, and the 2-adic valuation of 2n is v2(n) + 1 (H1). So the number of odd prime factors is
bounded as soon as v2(n) is bounded for unitary perfect numbers with a repeated odd prime (H2).
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) → padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1
end
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H1
-- END Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1

-- BEGIN Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2.R1
section

/-!
# Evenness and the factor `2 ^ a + 1` as premises (`Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2.R1`)

`H1` is a lemma about every unitary perfect number `n`, with `a = padicValNat 2 n`: `n` is even
(`0 < a`), and `2 ^ a + 1` divides the odd part `n / 2 ^ a`. Both follow from the balance equation
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`: an odd `n` would make the product
divisible by `2 ^ (number of prime factors)`, and for even `n` the odd factor `1 + 2 ^ a` divides
`2 ^ (a + 1) * (n / 2 ^ a)`.

`H2` is the step `R1.H2.R3.H2.R2.H3.R1.H2` with these two facts as additional premises on `n`.
`main` discharges the premises from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1_H2_R1

/-- Every unitary perfect number is even and `2 ^ a + 1` divides its odd part. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

/-- The step with evenness and the divisibility as premises. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) → padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1_H2_R1
end
-- STEP Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2.R1.H1
-- END Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2.R1

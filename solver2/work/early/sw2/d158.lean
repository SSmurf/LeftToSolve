import Mathlib
import FormalConjectures.Paper.ReedOmegaDeltaChi
import FormalConjectures.Paper.RiemannHypothesisEquivalents
import FormalConjectures.Wikipedia.RefactorableNumber
import FormalConjectures.Wikipedia.RegularPrimes
set_option maxHeartbeats 40000

-- BEGIN ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2
section

/-!
# ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture: split on whether χ ≤ ω

H1 is the case χ(G) ≤ ω(G) (e.g. perfect graphs), which follows from ω ≤ Δ + 1.
H2 is the open case ω(G) < χ(G).
-/

-- Credit: @dogaozden

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2

/-- The case χ ≤ ω. -/
def H1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), G.chromaticNumber ≤ G.ecliqueNum →
    2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2

/-- The open case ω < χ. -/
def H2 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), G.ecliqueNum < G.chromaticNumber →
    2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2
end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2
end
-- STEP ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H1
example : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2.H1 := by
  unfold OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H1
-- END ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2

-- BEGIN RefactorableNumber.no_three_consecutive_refactorable.R1
section

/-!
Reduction of the refactorable-triple theorem to a fourth-power criterion and
Ljunggren's equation. The elementary odd-square argument is proved below.
-/

-- Reduction RefactorableNumber.no_three_consecutive_refactorable.R1 of Zelinsky's Theorem (2002)
-- Credit: @limaries30
-- Following Joshua Zelinsky, J. Integer Sequences 5 (2002), Article 02.2.8, Theorem 59.
-- https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf
-- H1 isolates the divisor-count and quadratic-residue argument.
-- H2 is the independent Ljunggren equation classification.
-- Neither hypothesis is proved here; this is a conditional reduction.

namespace OMA.R_RefactorableNumber_no_three_consecutive_refactorable_R1

/-- The odd prime exponents of a refactorable successor of an odd square are
divisible by four, so that successor is twice a fourth power. -/
def H1 : Prop :=
  ∀ x : ℕ, Odd x → (x ^ 2 + 1).IsRefactorable →
    ∃ y : ℕ, x ^ 2 + 1 = 2 * y ^ 4

/-- Ljunggren: the only nonnegative first coordinates are 1 and 239. -/
def H2 : Prop :=
  ∀ x y : ℕ, x ^ 2 + 1 = 2 * y ^ 4 → x = 1 ∨ x = 239

lemma odd_refactorable_square {n : ℕ} (hn : n.IsRefactorable) (ho : Odd n) :
    ∃ x : ℕ, n = x ^ 2 := by
  have hn0 : n ≠ 0 := by have := hn.pos; omega
  have hcount : Odd n.divisors.card := ho.of_dvd_nat hn.2
  have hexp (p : ℕ) (hp : p ∈ n.primeFactors) : Even (n.factorization p) := by
    have hd : n.factorization p + 1 ∣ n.divisors.card := by
      rw [Nat.card_divisors hn0]
      exact Finset.dvd_prod_of_mem _ hp
    have := Nat.odd_iff.mp (hcount.of_dvd_nat hd)
    exact Nat.even_iff.mpr (by omega)
  have hs : IsSquare n := by
    rw [← Nat.prod_factorization_pow_eq_self hn0, Finsupp.prod]
    apply Finset.isSquare_prod
    intro p hp
    obtain ⟨k, hk⟩ := hexp p (by simpa using hp)
    refine ⟨p ^ k, ?_⟩
    rw [hk, pow_add]
  exact hs.exists_sq

lemma odd_pair_first_eq_one (h1 : H1) (h2 : H2) {n : ℕ}
    (ho : Odd n) (hn : n.IsRefactorable) (hs : (n + 1).IsRefactorable) : n = 1 := by
  obtain ⟨x, hx⟩ := odd_refactorable_square hn ho
  have hxo : Odd x := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (hx ▸ ho)
  obtain ⟨y, hy⟩ := h1 x hxo (by simpa [hx] using hs)
  rcases h2 x y hy with h | h
  · simpa [h] using hx
  · have hnval : n = 57121 := by norm_num [h] at hx; exact hx
    have bad : ¬ Nat.IsRefactorable 57122 := by decide +kernel
    exact False.elim (bad (by simpa [hnval] using hs))
end OMA.R_RefactorableNumber_no_three_consecutive_refactorable_R1
end
-- STEP RefactorableNumber.no_three_consecutive_refactorable.R1.H1
example : OMA.R_RefactorableNumber_no_three_consecutive_refactorable_R1.H1 := by
  unfold OMA.R_RefactorableNumber_no_three_consecutive_refactorable_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RefactorableNumber.no_three_consecutive_refactorable.R1.H1
-- STEP RefactorableNumber.no_three_consecutive_refactorable.R1.H2
example : OMA.R_RefactorableNumber_no_three_consecutive_refactorable_R1.H2 := by
  unfold OMA.R_RefactorableNumber_no_three_consecutive_refactorable_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RefactorableNumber.no_three_consecutive_refactorable.R1.H2
-- END RefactorableNumber.no_three_consecutive_refactorable.R1

-- BEGIN RegularPrimes.infinitude_of_irregularprimes.R1
section

-- Credit: @marcusbuffett
-- The auxiliary numerator lemma is adapted from Riccardo Brasca and contributors,
-- https://github.com/riccardobrasca/KummerCriterion, commit
-- d6f2d56131fb9a992bcfc97e46aa1dec7d8c7018, IrregularPrimes/RatNumerator.lean, Apache-2.0.

namespace OMA.R_RegularPrimes_infinitude_of_irregularprimes_R1

/-- Analytic growth of the divided Bernoulli numbers along even multiples. -/
def H1 : Prop := ∀ d : ℕ, 0 < d → ∃ n : ℕ, 0 < n ∧ Even n ∧ d ∣ n ∧
    1 < |(((bernoulli n / n : ℚ) : ℝ))|

/-- Von Staudt-Clausen excludes the zero residue, and the Kummer congruence
transfers a numerator divisor to the even representative in the fundamental range. -/
def H2 : Prop := ∀ p n : ℕ, p.Prime → 0 < n → Even n → (p : ℤ) ∣ (bernoulli n / n).num →
    ∃ k ∈ Finset.Icc 2 (p-3), Even k ∧ n ≡ k [MOD p-1] ∧ (p : ℤ) ∣ (bernoulli' k).num

/-- The class-number direction of Kummer's criterion. -/
def H3 : Prop := ∀ (p : ℕ) [Fact p.Prime], RegularPrimes.IsRegularPrime p →
    ∀ k ∈ Finset.Icc 2 (p-3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num

theorem exists_prime_dvd_num_of_one_lt_abs
    {q : ℚ} (hq : (1 : ℝ) < |(q : ℝ)|) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ q.num := by
  have hq_rat : (1 : ℚ) < |q| := by
    exact_mod_cast hq
  have hnum_gt_den_int : ((|q|).den : ℤ) < (|q|).num := by
    have hnot : ¬ (|q|).num ≤ ((|q|).den : ℤ) := fun hle =>
      (not_le_of_gt hq_rat) ((Rat.num_le_denom_iff).mp hle)
    exact lt_of_not_ge hnot
  have hden_lt_num : q.den < q.num.natAbs := by
    have hcast : (q.den : ℤ) < (q.num.natAbs : ℤ) := by
      simpa using hnum_gt_den_int
    exact_mod_cast hcast
  have hone_lt_num : 1 < q.num.natAbs :=
    lt_of_le_of_lt (Nat.succ_le_iff.mpr q.den_pos) hden_lt_num
  obtain ⟨p, hp, hpdvd⟩ :=
    Nat.exists_prime_and_dvd (show q.num.natAbs ≠ 1 by omega)
  exact ⟨p, hp, (Int.natCast_dvd (m := p) (n := q.num)).mpr hpdvd⟩
end OMA.R_RegularPrimes_infinitude_of_irregularprimes_R1
end
-- STEP RegularPrimes.infinitude_of_irregularprimes.R1.H1
example : OMA.R_RegularPrimes_infinitude_of_irregularprimes_R1.H1 := by
  unfold OMA.R_RegularPrimes_infinitude_of_irregularprimes_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RegularPrimes.infinitude_of_irregularprimes.R1.H1
-- STEP RegularPrimes.infinitude_of_irregularprimes.R1.H2
example : OMA.R_RegularPrimes_infinitude_of_irregularprimes_R1.H2 := by
  unfold OMA.R_RegularPrimes_infinitude_of_irregularprimes_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RegularPrimes.infinitude_of_irregularprimes.R1.H2
-- STEP RegularPrimes.infinitude_of_irregularprimes.R1.H3
example : OMA.R_RegularPrimes_infinitude_of_irregularprimes_R1.H3 := by
  unfold OMA.R_RegularPrimes_infinitude_of_irregularprimes_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RegularPrimes.infinitude_of_irregularprimes.R1.H3
-- END RegularPrimes.infinitude_of_irregularprimes.R1

-- BEGIN RegularPrimes.isRegularPrime_iff_Bernoulli.R1
section

-- Reduction RegularPrimes.isRegularPrime_iff_Bernoulli.R1 of Infinite Regular Primes — isRegularPrime iff Bernoulli
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The two halves of Kummer's criterion

Kummer's criterion identifies regularity of `p` (the non-divisibility of the class number of
`ℚ(ζ_p)`) with the non-divisibility of the numerators of `B 2, B 4, …, B (p - 3)`.  The two
implications are proved by completely different means, and it is worth separating them.

* `H1` (regularity obstructs Bernoulli divisibility) is the half that goes through the analytic
  class number formula: an irregular index `k` is a zero of the `p`-adic `L`-function, which forces
  `p` into the class number.  This is the direction that produces *irregular* primes.
* `H2` (Bernoulli divisibility obstructs regularity) is the half that converts a concrete
  divisibility `p ∣ (B k).num` into a statement about the class group, via Kummer's construction of
  an unramified cyclic extension and the reflection theorem for the `p`-part of the class group.

Neither direction is in Mathlib.  Together they are the statement, and the assembly is formal.
-/

namespace OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R1

open scoped NumberField

/-- A regular prime `p` divides the numerator of none of `B 2, B 4, …, B (p - 3)`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], RegularPrimes.IsRegularPrime p →
    ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num

/-- If `p` divides the numerator of none of `B 2, B 4, …, B (p - 3)`, then `p` is regular. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num) →
    RegularPrimes.IsRegularPrime p
end OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R1
end
-- STEP RegularPrimes.isRegularPrime_iff_Bernoulli.R1.H1
example : OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R1.H1 := by
  unfold OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RegularPrimes.isRegularPrime_iff_Bernoulli.R1.H1
-- STEP RegularPrimes.isRegularPrime_iff_Bernoulli.R1.H2
example : OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R1.H2 := by
  unfold OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RegularPrimes.isRegularPrime_iff_Bernoulli.R1.H2
-- END RegularPrimes.isRegularPrime_iff_Bernoulli.R1

-- BEGIN RegularPrimes.not_isRegularPrime_37.R1
section

-- Reduction RegularPrimes.not_isRegularPrime_37.R1 of Infinite Regular Primes — not isRegularPrime 37
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Two independent inputs to the irregularity of 37

`37` is the smallest irregular prime, and the standard proof has exactly two inputs of a very
different nature.

* `H1` is an arithmetic computation: `37` divides the numerator of `B 32`.  This is the concrete
  "irregular pair" `(37, 32)`, and `B 32 = -7709321041217 / 510` with
  `7709321041217 = 37 ^ 2 * 683 * 30539`.
* `H2` is Kummer's criterion for this single prime: irregularity of `37` is *equivalent* to
  divisibility of the numerator of one of `B 2, B 4, …, B 34`.  This is the deep input (it relates
  the `p`-part of the class number of `ℚ(ζ 37)` to Bernoulli numbers) and it is not in Mathlib.

Given both, irregularity of `37` is immediate: `32` is one of the even indices below `37 - 3`, so
Kummer's criterion together with `H1` rules out regularity.
-/

namespace OMA.R_RegularPrimes_not_isRegularPrime_37_R1

/-- `37` divides the numerator of the Bernoulli number `B 32`. -/
def H1 : Prop :=
  (37 : ℤ) ∣ (bernoulli' 32).num

/-- Kummer's criterion at `p = 37`: `37` is regular exactly when it divides the numerator of none
of `B 2, B 4, …, B 34`. -/
def H2 : Prop :=
  @RegularPrimes.IsRegularPrime 37 (by decide) ↔
    ∀ k ∈ Finset.Icc 2 (37 - 3), Even k → ¬ (37 : ℤ) ∣ (bernoulli' k).num
end OMA.R_RegularPrimes_not_isRegularPrime_37_R1
end
-- STEP RegularPrimes.not_isRegularPrime_37.R1.H1
example : OMA.R_RegularPrimes_not_isRegularPrime_37_R1.H1 := by
  unfold OMA.R_RegularPrimes_not_isRegularPrime_37_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RegularPrimes.not_isRegularPrime_37.R1.H1
-- STEP RegularPrimes.not_isRegularPrime_37.R1.H2
example : OMA.R_RegularPrimes_not_isRegularPrime_37_R1.H2 := by
  unfold OMA.R_RegularPrimes_not_isRegularPrime_37_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RegularPrimes.not_isRegularPrime_37.R1.H2
-- END RegularPrimes.not_isRegularPrime_37.R1

-- BEGIN RegularPrimes.small_regular_primes.R1
section

-- Reduction RegularPrimes.small_regular_primes.R1 of Infinite Regular Primes — small regular primes
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The eleven small regular primes

That `2, 3, 5, …, 31` are regular is a finite verification, and it factors into two independent
inputs.

* `H1` is Kummer's criterion in general form: regularity of `p` is equivalent to `p` dividing the
  numerator of none of `B 2, B 4, …, B (p - 3)`.  This is the deep input (it is the statement
  `RegularPrimes.isRegularPrime_iff_Bernoulli` of the same file); it is used once per prime, at
  `p = 2, 3, …, 31`.
* `H2` is the concrete arithmetic: for each of the eleven primes and each even `k ≤ p - 3`, the
  numerator of `B k` is not divisible by `p`.  Only two Bernoulli numerators are involved, those of
  `B 2 = 1/6` and `B 4 = -1/30`, together with `B 6 = 1/42, …, B 28`, so `H2` is a finite
  computation with `decide`-style content, but it is genuinely separate from `H1`.

The reduction's content is the assembly: for each of the eleven primes, exhibit the primality
witness and rewrite regularity through `H1`, then discharge the Bernoulli side condition with `H2`.
-/

namespace OMA.R_RegularPrimes_small_regular_primes_R1

open scoped NumberField

/-- Kummer's criterion: `p` is regular exactly when it divides no numerator among
`B 2, B 4, …, B (p - 3)`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], RegularPrimes.IsRegularPrime p ↔
    ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num

/-- The Bernoulli numerators for the eleven primes below `37` are not divisible by the prime. -/
def H2 : Prop :=
  ∀ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ),
    ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num
end OMA.R_RegularPrimes_small_regular_primes_R1
end
-- STEP RegularPrimes.small_regular_primes.R1.H1
example : OMA.R_RegularPrimes_small_regular_primes_R1.H1 := by
  unfold OMA.R_RegularPrimes_small_regular_primes_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RegularPrimes.small_regular_primes.R1.H1
-- STEP RegularPrimes.small_regular_primes.R1.H2
example : OMA.R_RegularPrimes_small_regular_primes_R1.H2 := by
  unfold OMA.R_RegularPrimes_small_regular_primes_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RegularPrimes.small_regular_primes.R1.H2
-- END RegularPrimes.small_regular_primes.R1

-- BEGIN RiemannHypothesis.beurling_nyman_criterion.R1
section

-- Reduction RiemannHypothesis.beurling_nyman_criterion.R1 of the Beurling-Nyman criterion
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The Beurling-Nyman criterion, split into its two implications

The Beurling-Nyman criterion identifies the Riemann Hypothesis with the density in `L²(0, 1)` of
the finite linear combinations

$$\sum_{\nu = 1}^{n} c_{\nu}\,\rho_{\theta_{\nu}}, \qquad \theta_{\nu} \in (0, 1], \quad
\sum_{\nu = 1}^{n} c_{\nu}\,\theta_{\nu} = 0 .$$

The two implications are proved by completely different means and it is worth separating them.

* `H1` (RH forces density) goes through the explicit formula: under RH the test functions of the
  Nyman–Beurling space are dense because the zeros give enough control over the corresponding
  dilations.

* `H2` (density forces RH) is the converse, and is the harder direction of the equivalence: a
  failure of RH produces a functional vanishing on the space, equivalently a nonzero element of
  the orthogonal complement, which forbids density.

Neither direction is in Mathlib, and neither is a formal consequence of the other.  Together they
are the statement, and the assembly is formal.
-/

namespace OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1

/-- The forward direction: the Riemann Hypothesis implies that the Beurling–Nyman space is dense
in `L²(0, 1)`. -/
def H1 : Prop :=
  RiemannHypothesis →
    Dense { RiemannHypothesis.fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) }

/-- The converse direction: density of the Beurling–Nyman space in `L²(0, 1)` implies the
Riemann Hypothesis. -/
def H2 : Prop :=
  Dense { RiemannHypothesis.fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) } →
    RiemannHypothesis
end OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1
end
-- STEP RiemannHypothesis.beurling_nyman_criterion.R1.H1
example : OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1.H1 := by
  unfold OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.beurling_nyman_criterion.R1.H1
-- STEP RiemannHypothesis.beurling_nyman_criterion.R1.H2
example : OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1.H2 := by
  unfold OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.beurling_nyman_criterion.R1.H2
-- END RiemannHypothesis.beurling_nyman_criterion.R1

-- BEGIN RiemannHypothesis.beurling_nyman_criterion.R1.H1.R1
section

/-! A closed linear space containing all initial interval indicators is all
of real L². Orthogonality converts membership into vanishing interval integrals;
the pi-lambda theorem and uniqueness of an integrable density finish. -/
-- Credit: @marcusbuffett
namespace OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1
open MeasureTheory Set Filter RiemannHypothesis
open scoped RealInnerProductSpace

/-- Approximation of the single constant by the constrained fractional-part sums. -/
def H1 : Prop := RiemannHypothesis →
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (volume.restrict (Ioc (0:ℝ) 1)) univ)
    (1:ℝ) ∈ closure { RiemannHypothesis.fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) }

/-- Dilation of an approximation of one gives each initial-interval indicator. -/
def H2 : Prop :=
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let S := { RiemannHypothesis.fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) }
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1:ℝ) ∈ closure S →
  ∀ a : ℝ, indicatorConstLp 2 measurableSet_Iic (measure_ne_top μ (Iic a)) (1:ℝ) ∈ closure S

lemma dense_Iic {μ : Measure ℝ} [IsFiniteMeasure μ] (V : Submodule ℝ (Lp ℝ 2 μ))
    (one : indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1:ℝ) ∈ V.topologicalClosure)
    (rays : ∀ t : ℝ, indicatorConstLp 2 measurableSet_Iic (measure_ne_top μ (Iic t)) (1:ℝ) ∈ V.topologicalClosure) :
    Dense (V : Set (Lp ℝ 2 μ)) := by
  have zero : Vᗮ = ⊥ := by
    apply bot_unique
    intro f fin
    have orth : f ∈ V.topologicalClosureᗮ := by rwa [Submodule.orthogonal_closure]
    have int : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
    have whole := orth _ one
    rw [L2.inner_indicatorConstLp_one,Measure.restrict_univ] at whole
    have ray (t : ℝ) : ∫ x in Iic t, f x ∂μ=0 := by
      rw [←L2.inner_indicatorConstLp_one measurableSet_Iic (measure_ne_top μ _) f]
      exact orth _ (rays t)
    have all (s : Set ℝ) (ms : MeasurableSet s) : ∫ x in s,f x ∂μ=0 := by
      induction s,ms using MeasurableSpace.induction_on_inter (borel_eq_generateFrom_Iic (α := ℝ)) isPiSystem_Iic with
      | empty => simp
      | basic s h => obtain ⟨t,rfl⟩ := h; exact ray t
      | compl s ms ih =>
        have e := integral_add_compl ms int
        rw [ih,whole] at e
        simpa using e
      | iUnion f d m ih => rw [integral_iUnion m d int.integrableOn]; simp [ih]
    have he := int.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ => all s hs)
    apply Lp.ext
    exact he.trans (Lp.coeFn_zero ℝ 2 μ).symm
  have htop : V.topologicalClosure=⊤ := by
    rw [←V.orthogonal_orthogonal_eq_closure,zero,Submodule.bot_orthogonal_eq_top]
  exact dense_iff_closure_eq.mpr (by rw [←Submodule.topologicalClosure_coe,htop]; rfl)

lemma sums_subspace :
    ∃ V : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ioc (0:ℝ) 1))),
      (V : Set _) = { RiemannHypothesis.fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) } := by
  refine ⟨{ carrier := _
            zero_mem' := ?_
            add_mem' := ?_
            smul_mem' := ?_ },rfl⟩
  · rintro f g ⟨n,c,t,ht,hc,rfl⟩ ⟨m,d,u,hu,hd,rfl⟩
    refine ⟨n+m,Fin.append c d,Fin.append t u,?_,?_,?_⟩
    · intro i
      exact Fin.addCases (fun j => by simpa using ht j) (fun j => by simpa using hu j) i
    · simpa only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,hc,hd,add_zero]
    · simp [fractScalarInvSumL2,Fin.sum_univ_add]
  · refine ⟨0,Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),by simp,?_⟩
    simp [fractScalarInvSumL2]
  · rintro k f ⟨n,c,t,ht,hc,rfl⟩
    refine ⟨n,fun i => k*c i,t,ht,?_,?_⟩
    · simp only [mul_assoc,←Finset.mul_sum,hc,mul_zero]
    · simp [fractScalarInvSumL2,Finset.smul_sum,mul_smul]
end OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1
end
-- STEP RiemannHypothesis.beurling_nyman_criterion.R1.H1.R1.H1
example : OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1.H1 := by
  unfold OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.beurling_nyman_criterion.R1.H1.R1.H1
-- STEP RiemannHypothesis.beurling_nyman_criterion.R1.H1.R1.H2
example : OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1.H2 := by
  unfold OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.beurling_nyman_criterion.R1.H1.R1.H2
-- END RiemannHypothesis.beurling_nyman_criterion.R1.H1.R1

-- BEGIN RiemannHypothesis.beurling_nyman_criterion.R1.H1.R1.H1.R1
section

/-! Báez-Duarte's strong criterion uses unconstrained reciprocal-integer
dilations on the positive half-line (arXiv:math/0205003). Beyond one, their
linear combination is exactly its first moment divided by x. Thus its
half-line error controls both the restricted error and the cost of adding
a single parameter 1 to enforce the catalogue's zero-moment constraint. -/
namespace OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1_H1_R1
open RiemannHypothesis MeasureTheory Set
open scoped ENNReal

/-- Positive-half-line approximation by reciprocal-integer dilations. -/
def H1 : Prop := RiemannHypothesis → ∀ ε : ℝ, 0<ε → ∃ n : ℕ, ∃ c : Fin n → ℝ,
  eLpNorm (fun x : ℝ => (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x -
    ∑ i, c i * fractScalarInv (1 / ((i.val:ℝ)+1)) x) 2 (volume.restrict (Ioi 0)) < ENNReal.ofReal ε

/-- Restriction to (0,1] and the tail on (1,2] control the local error and first moment. -/
def H2 : Prop := ∀ (n : ℕ) (c : Fin n → ℝ),
  let θ := fun i : Fin n => 1/((i.val:ℝ)+1)
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let one := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1:ℝ)
  let E := eLpNorm (fun x : ℝ => (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x -
    ∑ i, c i * fractScalarInv (θ i) x) 2 (volume.restrict (Ioi 0))
  E ≠ ⊤ → dist one (fractScalarInvSumL2 n c θ) + |∑ i, c i*θ i| ≤ 3*E.toReal
end OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1_H1_R1
end
-- STEP RiemannHypothesis.beurling_nyman_criterion.R1.H1.R1.H1.R1.H2
example : OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.beurling_nyman_criterion.R1.H1.R1.H1.R1.H2
-- END RiemannHypothesis.beurling_nyman_criterion.R1.H1.R1.H1.R1

-- BEGIN RiemannHypothesis.li_criterion.R1
section

-- Reduction RiemannHypothesis.li_criterion.R1 of Li's Criterion
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Li's criterion, split into its two implications

Li's criterion identifies the Riemann Hypothesis with the positivity of the sequence

$$\lambda_n = \sum_\rho \left(1 - \left(1 - \frac{1}{\rho}\right)^n\right),$$

summed over the nontrivial zeros of the Riemann zeta function.

The two implications are proved by completely different means, and it is worth separating them.

* `H1` (the Riemann Hypothesis forces every `λₙ` to be positive) is the direction that goes through
  the explicit formula: under RH one controls the zeros directly and each summand has positive real
  part.
* `H2` (positivity of every `λₙ` forces the Riemann Hypothesis) is the converse, which needs the
  asymptotic analysis of `λₙ` for large `n`: the exponential growth rate of `λₙ` detects whether
  zeros off the critical line exist.

Neither direction is in Mathlib, and neither is a formal consequence of the other. Together they are
the statement, and the assembly is formal.
-/

namespace OMA.R_RiemannHypothesis_li_criterion_R1

/-- The forward direction of Li's criterion: the Riemann Hypothesis implies that every `λₙ` with
`n > 0` is positive. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ n > 0, 0 < RiemannHypothesis.lambda n

/-- The converse direction of Li's criterion: if every `λₙ` with `n > 0` is positive, then the
Riemann Hypothesis holds. -/
def H2 : Prop :=
  (∀ n > 0, 0 < RiemannHypothesis.lambda n) → RiemannHypothesis
end OMA.R_RiemannHypothesis_li_criterion_R1
end
-- STEP RiemannHypothesis.li_criterion.R1.H1
example : OMA.R_RiemannHypothesis_li_criterion_R1.H1 := by
  unfold OMA.R_RiemannHypothesis_li_criterion_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.li_criterion.R1.H1
-- STEP RiemannHypothesis.li_criterion.R1.H2
example : OMA.R_RiemannHypothesis_li_criterion_R1.H2 := by
  unfold OMA.R_RiemannHypothesis_li_criterion_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.li_criterion.R1.H2
-- END RiemannHypothesis.li_criterion.R1

-- ANC R RiemannHypothesis.robin_criterion.R1
section

-- Reduction RiemannHypothesis.robin_criterion.R1 of Robin's criterion
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Robin's criterion, split into its two implications

Robin's criterion identifies the Riemann Hypothesis with an explicit inequality involving the sum of
divisors:

$$\mathrm{RH} \iff \forall n > 5040,\ \sigma_1(n) < e^{\gamma}\, n \log\log n .$$

The two implications are proved by completely different means, and it is worth separating them.

* `H1` is the direction from the Riemann Hypothesis to the inequality.  It is the one that follows
  from an explicit bound for `|ψ(x) - x|` (equivalently from the error term in the prime number
  theorem), transferred to `σ₁` through the hyperbola identity; it needs the zero-free region that RH
  provides, but no asymptotic analysis of `σ₁` itself.
* `H2` is the converse: the inequality for all `n > 5040` forces the Riemann Hypothesis.  Any zero
  off the critical line produces infinitely many `n` for which `σ₁(n)` exceeds the right-hand side
  (Robin's and Lagarias' argument via highly composite `n`), so this direction is a statement about
  the growth of `σ₁` along extremal integers.

Neither direction is in Mathlib, and neither is a formal consequence of the other. Together they are
the statement, and the assembly is formal.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1

open Real
open scoped ArithmeticFunction.sigma

/-- The forward direction of Robin's criterion: the Riemann Hypothesis implies the inequality for
every `n > 5040`. -/
def H1 : Prop :=
  RiemannHypothesis →
    ∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n)

/-- The converse direction of Robin's criterion: the inequality for every `n > 5040` implies the
Riemann Hypothesis. -/
def H2 : Prop :=
  (∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n)) →
    RiemannHypothesis
end OMA.R_RiemannHypothesis_robin_criterion_R1
end

-- ANC R RiemannHypothesis.robin_criterion.R1.H1.R1
section

/-!
# Finite and analytic ranges of Robin's forward implication

The finite certificate concerns the divisor-sum inequality through the
cutoff used in the existing Robin formalization. Beyond that cutoff it
suffices to bound the logarithm of the divisor-sum ratio under RH.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1

open Real
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n : ℕ, 5040 < n → log n ≤ exp 30 →
    σ 1 n < exp eulerMascheroniConstant * n * log (log n)

def H2 : Prop :=
  RiemannHypothesis → ∀ n : ℕ, 5040 < n → exp 30 < log n →
    log ((σ 1 n : ℝ) / n) < eulerMascheroniConstant + log (log (log n))
end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1
end

-- ANC R RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1
section
/- Copyright (c) 2026 Jonas Whidden. All rights reserved.
Portions adapted under Apache-2.0 from kimihiro64/Robin1984 at
e3697139babfe0f6cc7a76a08bf41a92aa7a2978, CAProfile, PrimeReferenceSign,
ExponentProxyBound and AbundancyExponentBound. The finite-support benchmark
separates the two remaining prime estimates from the divisor arithmetic. -/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1

open Real
open scoped ArithmeticFunction.sigma

/-- Conditional upper estimate for the finite prime benchmark. The correction
over T is a partial sum of the absolutely convergent Euler product correction. -/
def H1 : Prop := RiemannHypothesis → ∀ H : ℝ, exp 30 < H →
    ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) →
      (∑ p ∈ T, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
        (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - log p / (H * log H))) +
        H / (H * log H) <
        eulerMascheroniConstant + log (log H) +
          (113/50 : ℝ) * (H^(-(1/2 : ℝ)) * (log H)⁻¹)

/-- Conditional lower estimate for the loss paid by the exponent at every
prime up to half the height, including primes absent from the factorization. -/
def H2 : Prop := RiemannHypothesis → ∀ H : ℝ, exp 30 < H →
    (113/50 : ℝ) * (H^(-(1/2 : ℝ)) * (log H)⁻¹) ≤
      ∑ p ∈ Nat.primesLE ⌊H/2⌋₊, min (log p / (H * log H)) ((p : ℝ)⁻¹ ^ 2)


theorem robin_prime_reference_atom_sign {u v : Real} (hu : 1 < u) (hv : 1 < v) :
    And (u <= v -> 0 <= 1 / u - Real.log u / (v * Real.log v))
      (v <= u -> 1 / u - Real.log u / (v * Real.log v) <= 0) := by
  have huPos : 0 < u := by linarith
  have hvPos : 0 < v := by linarith
  have hLogU := Real.log_pos hu
  have hLogV := Real.log_pos hv
  have hFactor : 0 < u * (v * Real.log v) := by positivity
  have hEq : (1 / u - Real.log u / (v * Real.log v)) *
      (u * (v * Real.log v)) = v * Real.log v - u * Real.log u := by
    field_simp
  constructor
  . intro h
    have hLog := Real.log_le_log huPos h
    have hMul : u * Real.log u <= v * Real.log v := by gcongr
    nlinarith
  . intro h
    have hLog := Real.log_le_log hvPos h
    have hMul : v * Real.log v <= u * Real.log u := by gcongr
    nlinarith

theorem robin_absent_prime_cost {H p : Real} (hH : 2 <= H) (hp : 2 <= p) (hpH : p <= H / 2) :
    (Inv.inv p)^2 <= 1 / p - Real.log p / (H * Real.log H) := by
  have hHPos : 0 < H := by linarith
  have hpPos : 0 < p := by linarith
  have hpOne : 1 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogH := Real.log_pos hHOne
  have hLogP := Real.log_pos hpOne
  have hLog : Real.log p <= Real.log H := Real.log_le_log hpPos (by linarith)
  have hSmall : Real.log p / (H * Real.log H) <= 1 / H := by
    have h := div_le_div_of_nonneg_right hLog (mul_nonneg hHPos.le hLogH.le)
    have hEq : Real.log H / (H * Real.log H) = 1 / H := by field_simp
    exact h.trans_eq hEq
  have hInv : 1 / H <= 1 / (2 * p) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hLast : (Inv.inv p)^2 <= 1 / p - 1 / (2 * p) := by
    have hInvP : 0 < Inv.inv p := inv_pos.mpr hpPos
    have hInvLe : Inv.inv p <= (1 / 2 : Real) := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : Real) < 2) hp
    have hEq : 1 / p - 1 / (2 * p) = (1 / 2 : Real) * Inv.inv p := by ring
    rw [hEq]
    nlinarith
  linarith

/-- The a=0 branch is essential: omitted primes pay from the benchmark. -/
theorem robin_exponent_proxy_plus_cost_le_benchmark
    {H p : Real} (hH : 2 <= H) (hp : 2 <= p) (a : Nat) :
    (if a = 0 then 0 else 1 / (p : ℝ) - (a : ℝ) * log p / (H * log H) - ((p : ℝ)⁻¹)^(a + 1)) +
        (if p <= H / 2 then min (Real.log p / (H * Real.log H)) ((Inv.inv p)^2) else 0) <=
      (if p <= H then 1 / p - Real.log p / (H * Real.log H) else 0) := by
  have hpOne : 1 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogP := Real.log_pos hpOne
  have hLogH := Real.log_pos hHOne
  have hCost : 0 <= Real.log p / (H * Real.log H) := by positivity
  have hPow : 0 <= (Inv.inv p)^(a + 1) := by positivity
  have hSigns := robin_prime_reference_atom_sign hpOne hHOne
  by_cases ha : a = 0
  . subst a
    rw [if_pos rfl, zero_add]
    by_cases hpHalf : p <= H / 2
    . have hpFull : p <= H := by linarith
      rw [if_pos hpHalf, if_pos hpFull]
      exact (min_le_right _ _).trans (robin_absent_prime_cost hH hp hpHalf)
    . rw [if_neg hpHalf]
      split_ifs with hpFull
      . exact hSigns.1 hpFull
      . exact le_rfl
  . have haOne : 1 <= a := by omega
    have haReal : (1 : Real) <= a := by exact_mod_cast haOne
    rw [if_neg ha]
    have hMul : (a : Real) * Real.log p / (H * Real.log H) =
        (a : Real) * (Real.log p / (H * Real.log H)) := by ring
    rw [hMul]
    by_cases hpHalf : p <= H / 2
    . have hpFull : p <= H := by linarith
      rw [if_pos hpHalf, if_pos hpFull]
      by_cases haEq : a = 1
      . subst a
        norm_num
        linarith [min_le_right (Real.log p / (H * Real.log H)) (Inv.inv (p^2))]
      . have haTwo : (2 : Real) <= a := by exact_mod_cast (show 2 <= a by omega)
        have hMin := min_le_left (Real.log p / (H * Real.log H)) ((Inv.inv p)^2)
        nlinarith
    . rw [if_neg hpHalf, add_zero]
      by_cases hpFull : p <= H
      . rw [if_pos hpFull]
        nlinarith
      . rw [if_neg hpFull]
        have hNeg := hSigns.2 (le_of_lt (lt_of_not_ge hpFull))
        nlinarith

theorem robin_complete_exponent_proxy_bound
    {H : Real} (hH : 2 <= H) (a : Nat -> Nat) (S : Finset Nat)
    (hPrime : forall p, Membership.mem S p -> Nat.Prime p)
    (hContains : forall p, Membership.mem (Nat.primesLE (Nat.floor H)) p -> Membership.mem S p) :
    Finset.sum S (fun p => (if (a p) = 0 then 0 else 1 / (p : ℝ) - ((a p) : ℝ) * log p / (H * log H) - ((p : ℝ)⁻¹)^((a p) + 1))) +
        Finset.sum (Nat.primesLE (Nat.floor (H / 2)))
          (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2)) <=
      Finset.sum (Nat.primesLE (Nat.floor H))
        (fun p => 1 / (p : Real) - Real.log p / (H * Real.log H)) := by
  classical
  have hHNonneg : 0 <= H := by linarith
  have hHalfNonneg : 0 <= H / 2 := by linarith
  have hSubset : Nat.primesLE (Nat.floor H) <= S := hContains
  have hHalfSubset : Nat.primesLE (Nat.floor (H / 2)) <= S :=
    (Nat.primesLE_mono (Nat.floor_mono (by linarith : H / 2 <= H))).trans hSubset
  have hSum := Finset.sum_le_sum (s := S) (fun p hp =>
    robin_exponent_proxy_plus_cost_le_benchmark (p := (p : Real)) hH
      (by exact_mod_cast (hPrime p hp).two_le) (a p))
  rw [Finset.sum_add_distrib] at hSum
  have hFilter (y : Real) (hy : 0 <= y)
      (hSub : Nat.primesLE (Nat.floor y) <= S) :
      S.filter (fun p : Nat => (p : Real) <= y) = Nat.primesLE (Nat.floor y) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    . intro hp
      exact And.intro (Nat.le_floor hp.2) (hPrime p hp.1)
    . intro hp
      exact And.intro (hSub (Nat.mem_primesLE.mpr hp)) ((Nat.le_floor_iff hy).mp hp.1)
  rw [<- Finset.sum_filter, <- Finset.sum_filter,
    hFilter (H / 2) hHalfNonneg hHalfSubset, hFilter H hHNonneg hSubset] at hSum
  exact hSum
theorem one_sub_prime_zpow_neg_pos
    {p : Nat} (hp : 1 < (p : Real)) {j : Nat} (hj : 0 < j) :
    0 < 1 - (p : Real) ^ (-(j : Int)) := by
  have hp_nonneg : 0 <= (p : Real) := le_of_lt (lt_trans zero_lt_one hp)
  have hpow_gt_one : 1 < (p : Real) ^ j := by
    exact (one_lt_pow_iff_of_nonneg hp_nonneg hj.ne').mpr hp
  have hinv_lt_one : ((p : Real) ^ j)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hpow_gt_one
  rw [zpow_neg, zpow_natCast]
  exact sub_pos.mpr hinv_lt_one

theorem primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow
    {p k : Nat} (hp : 1 < (p : Real)) :
    (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(k + 1 : ℤ)))) =
      Real.log
        (((Finset.range (k + 1)).sum (fun i => (p : Real) ^ i)) /
          ((p : Real) ^ k)) := by
  have hA : 0 < 1 - (p : Real) ^ (-(k + 1 : Int)) := by
    simpa using
      one_sub_prime_zpow_neg_pos (p := p) hp (j := k + 1)
        (Nat.succ_pos k)
  have hB : 0 < 1 - (p : Real) ^ (-(1 : Int)) := by
    simpa using
      one_sub_prime_zpow_neg_pos (p := p) hp (j := 1)
        (by norm_num : 0 < 1)
  have hlog :
      (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(k + 1 : ℤ)))) =
        Real.log
          (((1 - (p : Real) ^ (-(k + 1 : Int))) /
            (1 - (p : Real) ^ (-(1 : Int))))) := by
    rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB)]
    ring
  rw [hlog]
  apply congrArg Real.log
  have hp_pos : 0 < (p : Real) := lt_trans zero_lt_one hp
  have hp0 : (p : Real) ≠ 0 := ne_of_gt hp_pos
  have hp1 : (p : Real) ≠ 1 := ne_of_gt hp
  have hz : (p : Real) ^ ((k : Int) + 1) = (p : Real) ^ (k + 1) := by
    simpa using zpow_natCast (p : Real) (k + 1)
  rw [geom_sum_eq hp1]
  rw [zpow_neg, zpow_neg, hz]
  norm_num
  field_simp [hp0, hp1]
  ring

theorem factorization_primeTowerTopCorrection_sum_eq_log_abundancy
    {n : Nat} (hn : n ≠ 0) :
    n.factorization.sum
        (fun p k =>
          (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(k + 1 : ℤ))))) =
      Real.log (((σ 1 n : ℝ) / n)) := by
  classical
  let localGain : Nat → Real := fun p =>
    ((Finset.range (n.factorization p + 1)).sum
        (fun i => (p : Real) ^ i)) /
      ((p : Real) ^ n.factorization p)
  have hsum :
      n.factorization.sum
          (fun p k =>
            (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(k + 1 : ℤ))))) =
        ∑ p ∈ n.factorization.support, Real.log (localGain p) := by
    rw [Finsupp.sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using hp)
    have hpReal : 1 < (p : Real) := by exact_mod_cast hpPrime.one_lt
    exact primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow (p := p) (k := n.factorization p) hpReal
  have hlocal_ne :
      ∀ p ∈ n.factorization.support, localGain p ≠ 0 := by
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using hp)
    have hp_pos : 0 < (p : Real) := by exact_mod_cast hpPrime.pos
    have hden : (p : Real) ^ n.factorization p ≠ 0 :=
      pow_ne_zero _ (ne_of_gt hp_pos)
    have hnum_pos :
        0 <
          (Finset.range (n.factorization p + 1)).sum
            (fun i => (p : Real) ^ i) := by
      refine Finset.sum_pos (fun i _hi => pow_pos hp_pos i) ?_
      exact ⟨0, by simp⟩
    dsimp [localGain]
    exact div_ne_zero (ne_of_gt hnum_pos) hden
  have hprod_log :
      (∑ p ∈ n.factorization.support, Real.log (localGain p)) =
        Real.log (∏ p ∈ n.factorization.support, localGain p) :=
    (Real.log_prod hlocal_ne).symm
  rw [hsum, hprod_log]
  apply congrArg Real.log
  have hsigma :
      (σ 1 n : Real) =
        ∏ p ∈ n.factorization.support,
          (Finset.range (n.factorization p + 1)).sum
            (fun i => (p : Real) ^ i) := by
    have h :=
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (k := 1) (n := n) hn
    rw [h]
    simp [Nat.support_factorization]
  have hnprod :
      (n : Real) =
        ∏ p ∈ n.factorization.support,
          (p : Real) ^ n.factorization p := by
    have hNat :
        (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
    exact_mod_cast hNat.symm
  rw [hsigma, hnprod]
  dsimp [localGain]
  rw [Finset.prod_div_distrib]

theorem robin_prime_factor_gain_le {p : Nat} (hp : Nat.Prime p) (a : Nat) :
    (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(a + 1 : ℤ)))) <=
      1 / (p : Real) - (Inv.inv (p : Real))^(a + 1) - (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
  have hpOne : (1 : Real) < p := by exact_mod_cast hp.one_lt
  have hPow : (p : Real)^(-(a + 1 : Int)) = (Inv.inv (p : Real))^(a + 1) := by
    rw [zpow_neg, show (a : Int) + 1 = ((a + 1 : Nat) : Int) by omega,
      zpow_natCast, <- inv_pow]
  have hNext : 0 < 1 - (Inv.inv (p : Real))^(a + 1) := by
    rw [<- hPow]
    exact one_sub_prime_zpow_neg_pos hpOne (by omega : 0 < a + 1)
  have hLog := Real.log_le_sub_one_of_pos hNext
  have hTop : (-Real.log (1 - (p : ℝ) ^ (-(a + 1 : ℤ)))) = -Real.log (1 - (Inv.inv (p : Real))^(a + 1)) := by
    rw [hPow]
  have hZero : (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) = -Real.log (1 - 1 / (p : Real)) := by
    norm_num [one_div]
  rw [hZero, hTop]
  linarith

theorem robin_log_abundancy_le_actual_proxy {n : Nat} (hn : Not (n = 0)) (H : Real) :
    Real.log (((σ 1 n : ℝ) / n)) <= (∑ p ∈ n.factorization.support, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
      Finset.sum n.factorization.support (fun p => (if (n.factorization p) = 0 then 0 else 1 / (p : ℝ) - ((n.factorization p) : ℝ) * log p / (H * log H) - ((p : ℝ)⁻¹)^((n.factorization p) + 1))) +
        Real.log (n : Real) / (H * Real.log H) := by
  classical
  have hPrime (p : Nat) (hp : Membership.mem n.factorization.support p) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
  have hGain := Finset.sum_le_sum (s := n.factorization.support)
    (fun p hp => robin_prime_factor_gain_le (hPrime p hp) (n.factorization p))
  have hGainEq := factorization_primeTowerTopCorrection_sum_eq_log_abundancy hn
  rw [Finsupp.sum] at hGainEq
  rw [hGainEq, Finset.sum_sub_distrib] at hGain
  rw [Finset.sum_neg_distrib]
  have hHeight : Finset.sum n.factorization.support
      (fun p => (n.factorization p : Real) * Real.log p / (H * Real.log H)) =
        Real.log (n : Real) / (H * Real.log H) := by
    rw [<- Finset.sum_div, Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have hProxy : Finset.sum n.factorization.support (fun p => (if (n.factorization p) = 0 then 0 else 1 / (p : ℝ) - ((n.factorization p) : ℝ) * log p / (H * log H) - ((p : ℝ)⁻¹)^((n.factorization p) + 1))) =
      Finset.sum n.factorization.support (fun p => 1 / (p : Real) - (Inv.inv (p : Real))^(n.factorization p + 1)) -
        Real.log (n : Real) / (H * Real.log H) := by
    rw [<- hHeight, <- Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hNe : Not (n.factorization p = 0) := Finsupp.mem_support_iff.mp hp
    rw [if_neg hNe]
    ring
  linarith
end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1
end

-- ANC R RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1
section

/- Copyright (c) 2026 Jonas Whidden. All rights reserved.
Prime block decomposition and explicit scalar from kimihiro64/Robin1984, commit
e3697139babfe0f6cc7a76a08bf41a92aa7a2978, Apache-2.0. -/
namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1
open Finset Real

/-- The analytic Abel-summation lower bound for the prime-square block under RH. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, exp 30 < H →
    let s := Real.sqrt (2 * H)
    let b := H / 2
    let err := (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (b ^ ((1 / 2 : ℝ) - 2) * (Real.log b)⁻¹ *
        (2 + (Real.log b)⁻¹ + 4 / (3 * (Real.log b)^2)))
    let L := 2 * s^(-(1 : ℝ)) * (Real.log s)⁻¹ -
      s^(-(1 : ℝ)) * ((Real.log s)^2)⁻¹ -
      (9 / 4 : ℝ) * s^(-(3 / 2 : ℝ)) * (Real.log s)⁻¹ -
      Real.log (2 * Real.pi) * s^(-(2 : ℝ)) * (Real.log s)⁻¹ -
      2 * b^(-(1 : ℝ)) * (Real.log b)⁻¹ - err
    L ≤ Chebyshev.theta s / (s^2 * Real.log s) +
      ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ^ 2

/-- The explicit numerical estimate for the scalar lower bound. -/
def H2 : Prop :=
  ∀ H : ℝ, exp 30 < H →
    let s := Real.sqrt (2 * H)
    let b := H / 2
    let err := (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (b ^ ((1 / 2 : ℝ) - 2) * (Real.log b)⁻¹ *
        (2 + (Real.log b)⁻¹ + 4 / (3 * (Real.log b)^2)))
    let L := 2 * s^(-(1 : ℝ)) * (Real.log s)⁻¹ -
      s^(-(1 : ℝ)) * ((Real.log s)^2)⁻¹ -
      (9 / 4 : ℝ) * s^(-(3 / 2 : ℝ)) * (Real.log s)⁻¹ -
      Real.log (2 * Real.pi) * s^(-(2 : ℝ)) * (Real.log s)⁻¹ -
      2 * b^(-(1 : ℝ)) * (Real.log b)⁻¹ - err
    (113/50 : ℝ) * (H^(-(1/2 : ℝ)) * (Real.log H)⁻¹) ≤ L

/-- Split the finite prime sum at s and bound each minimum on its own range. -/
def H3 : Prop :=
  ∀ H s b : ℝ, 1 < H → 1 < s → s ≤ b → H * log H ≤ s^2 * log s →
    Chebyshev.theta s / (s^2 * Real.log s) +
      ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ^ 2 ≤
      ∑ p ∈ Nat.primesLE ⌊b⌋₊, min (log p / (H * log H)) ((p : ℝ)⁻¹ ^ 2)
end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1
end

-- BEGIN RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1
section

/- Copyright (c) 2026 Jonas Whidden. All rights reserved.
The theta tail estimates are from Robin1984/Analytic/PrimeSquareAbelBound.lean,
kimihiro64/Robin1984, revision e3697139babfe0f6cc7a76a08bf41a92aa7a2978,
used under Apache-2.0. -/
namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1_H1_R1
open Real Finset MeasureTheory

/-- Lower tail estimate for the second theta weight under RH. -/
def H1 : Prop := RiemannHypothesis → ∀ s : ℝ, 366 ≤ s →
  2*s^(-(1:ℝ))*(log s)⁻¹-s^(-(1:ℝ))*((log s)^2)⁻¹-
    (9/4:ℝ)*s^(-(3/2:ℝ))*(log s)⁻¹-log (2*Real.pi)*s^(-(2:ℝ))*(log s)⁻¹ ≤ (∫ t in Set.Ioi s, ((2*log t+1)/(t^3*(log t)^2))*Chebyshev.theta t)

/-- Upper tail estimate, with the absolute sum over nontrivial zeros. -/
def H2 : Prop := RiemannHypothesis → ∀ b : ℝ, 2 ≤ b →
  (∫ t in Set.Ioi b, ((2*log t+1)/(t^3*(log t)^2))*Chebyshev.theta t) ≤ 2*b^(-(1:ℝ))*(log b)⁻¹ +
    (Real.eulerMascheroniConstant+2-log (4*Real.pi)) *
      (b^((1/2:ℝ)-2)*(log b)⁻¹*(2+(log b)⁻¹+4/(3*(log b)^2)))

/-- The exact finite Abel identity for the kernel 1/(t² log t). -/
def H3 : Prop := ∀ s b : ℝ, 1<s → s ≤ b →
  Chebyshev.theta s/(s^2*log s) +
    (∑ p ∈ (Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime, (p:ℝ)⁻¹^2) =
  Chebyshev.theta b/(b^2*log b) + (∫ t in Set.Ioc s b, ((2*log t+1)/(t^3*(log t)^2))*Chebyshev.theta t)

/-- Splitting the two convergent improper theta integrals at b. -/
def H4 : Prop := ∀ s b : ℝ, 366 ≤ s → s ≤ b →
  (∫ t in Set.Ioi s, ((2*log t+1)/(t^3*(log t)^2))*Chebyshev.theta t) - (∫ t in Set.Ioi b, ((2*log t+1)/(t^3*(log t)^2))*Chebyshev.theta t) = (∫ t in Set.Ioc s b, ((2*log t+1)/(t^3*(log t)^2))*Chebyshev.theta t)
end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1_H1_R1
end
-- STEP RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1
example : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1
-- STEP RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2
example : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2
-- STEP RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3
example : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  unfold OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3
-- STEP RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4
example : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  unfold OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4
-- END RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1

-- BEGIN RiemannHypothesis.weil_positivity_criterion.R1
section

-- Reduction RiemannHypothesis.weil_positivity_criterion.R1 of the Weil positivity criterion
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The Weil positivity criterion, split into its two implications

Weil's criterion identifies the Riemann Hypothesis with the positivity of the Weil functional on
test functions: for every `g` in `C_c(ℝ, ℝ)` with `ContDiff ℝ ∞ g` and `IsTestFunction g`,

$$W(g) = W_\infty\bigl(g \star \tilde g\bigr) + \sum_p W_p\bigl(g \star \tilde g\bigr) \le 0 .$$

The two implications are proved by completely different means, and it is worth separating them.

* `H1` (the Riemann Hypothesis implies the inequality) goes through the explicit formula: when RH
  holds, the Weil functional is a sum of positive terms indexed by the zeros on the critical line,
  which gives the sign directly.
* `H2` (the inequality for every test function implies the Riemann Hypothesis) is the converse and
  is the hard direction of Weil's criterion: a zero off the critical line produces a test function
  for which the functional becomes positive, by a careful choice of `g` concentrated on that zero
  (Weil's positivity argument, in the form of the Bombieri–Weil explicit formula).

Neither direction is in Mathlib, and neither is a formal consequence of the other. Together they are
the statement, and the assembly is formal.
-/

open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff
open RiemannHypothesis

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_R1

/-- The forward direction of Weil's criterion: the Riemann Hypothesis implies the positivity
inequality for every test function. -/
def H1 : Prop :=
  RiemannHypothesis →
    ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
      weilArchimedean (g ⋆ fun x ↦ g (-x)) +
        ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0

/-- The converse direction of Weil's criterion: the positivity inequality for every test function
implies the Riemann Hypothesis. -/
def H2 : Prop :=
  (∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
      weilArchimedean (g ⋆ fun x ↦ g (-x)) +
        ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0) →
    RiemannHypothesis
end OMA.R_RiemannHypothesis_weil_positivity_criterion_R1
end
-- STEP RiemannHypothesis.weil_positivity_criterion.R1.H1
example : OMA.R_RiemannHypothesis_weil_positivity_criterion_R1.H1 := by
  unfold OMA.R_RiemannHypothesis_weil_positivity_criterion_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.weil_positivity_criterion.R1.H1
-- STEP RiemannHypothesis.weil_positivity_criterion.R1.H2
example : OMA.R_RiemannHypothesis_weil_positivity_criterion_R1.H2 := by
  unfold OMA.R_RiemannHypothesis_weil_positivity_criterion_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.weil_positivity_criterion.R1.H2
-- END RiemannHypothesis.weil_positivity_criterion.R1

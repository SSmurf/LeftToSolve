import Mathlib
import FormalConjectures.Wikipedia.ABC
import FormalConjectures.Wikipedia.AgohGiuga
import FormalConjectures.Wikipedia.AlgebraicNormality
import FormalConjectures.Wikipedia.AlspachConjecture
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
set_option maxHeartbeats 40000

-- BEGIN ABC.abc.R1
section

/-!
# Fixed prime support and a height estimate for split cubics
Credit: @prophetlabs

The roots of T³ - 3XT - Y below are a-b, a+2b, and -2a-b.
The discriminant equation is Y² + 27z² = 4X³, with z=ab(a+b).
H1 is the classical fixed-support S-unit finiteness problem. H2 is the
remaining uniform estimate at large radical for this split cubic family.
-/
namespace OMA.R_ABC_abc_R1

def H1 : Prop :=
  ∀ S : Finset ℕ, {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
    (p.1 * p.2 * (p.1 + p.2)).primeFactors ⊆ S}.Finite

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    0 < z → X.Coprime z → B < ABC.radical z →
    Y^2 + 27 * (z : ℤ)^2 = 4 * (X : ℤ)^3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r*s + s*t + t*r = -3*(X : ℤ) ∧ r*s*t = Y) →
    2 * (X : ℝ) ≤ ((ABC.radical z : ℝ)^(1 + ε))^2
end OMA.R_ABC_abc_R1
end
-- STEP ABC.abc.R1.H1
example : OMA.R_ABC_abc_R1.H1 := by
  unfold OMA.R_ABC_abc_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ABC.abc.R1.H1
-- END ABC.abc.R1

-- BEGIN ABC.abc.variants.quality.R1
section

/-!
If the sum or the product of the summands is squarefree, the radical is
at least the sum. The logarithmic inequality therefore reduces to a
power inequality on triples with repeated prime factors on both sides.
-/

namespace OMA.R_ABC_abc_variants_quality_R1

def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime →
    a + b = c →
    1 < ABC.radical (a * b * c) ∧
      ((Squarefree c ∨ Squarefree (a * b)) → c ≤ ABC.radical (a * b * c))

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ ¬ Squarefree c ∧ ¬ Squarefree (a * b) ∧
      (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ)}.Finite

section Proof

private theorem quality_gt_iff (a b c : ℕ) (hc : 0 < c)
    (hrad : 1 < ABC.radical (a * b * c)) (ε : ℝ) :
    1 + ε < ABC.quality a b c ↔
      (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ) := by
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hr' : (1 : ℝ) < (ABC.radical (a * b * c) : ℝ) := by exact_mod_cast hrad
  have hrs : (0 : ℝ) < (ABC.radical (a * b * c) : ℝ) := by linarith
  rw [ABC.quality, lt_div_iff₀ (Real.log_pos hr'),
    ← Real.log_rpow hrs, Real.log_lt_log_iff (Real.rpow_pos_of_pos hrs _) hc']
end Proof
end OMA.R_ABC_abc_variants_quality_R1
end
-- STEP ABC.abc.variants.quality.R1.H1
example : OMA.R_ABC_abc_variants_quality_R1.H1 := by
  unfold OMA.R_ABC_abc_variants_quality_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ABC.abc.variants.quality.R1.H1
-- END ABC.abc.variants.quality.R1

-- BEGIN AgohGiuga.agoh_giuga.R1
section

-- Reduction AgohGiuga.agoh_giuga.R1 of Agoh-Giuga conjecture — agoh giuga
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
# Agoh's form of the Agoh-Giuga conjecture: Kellner's bridge + no strong Giuga number

Agoh's congruence `n B_{n-1} ≡ -1 (mod n)` is a statement about Bernoulli numbers;
Giuga's congruence `∑_{i=1}^{n-1} i^{n-1} ≡ -1 (mod n)` is elementary. Kellner
(B. C. Kellner, *The equivalence of Giuga's and Agoh's conjectures*, 2004) proved the two
congruences are equivalent for each `n ≥ 2`, via von Staudt-Clausen and Faulhaber's
formula. This separates the Bernoulli-number content from the arithmetic core.

* `H1` (known, Kellner 2004): for each `n ≥ 2`, Agoh's congruence holds iff Giuga's does.
* `H2` (open core, Giuga's conjecture): there is no strong Giuga number, i.e. no composite
  `n` with `n ∣ 1 + ∑_{i=1}^{n-1} i^{n-1}`. This core is itself split further in the
  reduction `AgohGiuga.agoh_giuga.variants.giuga.R1` (Carmichael + Giuga conditions).

`main` proves the prime direction by Fermat's little theorem and assembles the rest.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_R1

open AgohGiuga

/-- Kellner (2004): Agoh's Bernoulli congruence and Giuga's power-sum congruence agree for
every `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((∃ k : ℤ, let B := bernoulli' (n - 1); n * B.num + B.den = k * n ^ 2) ↔
      n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1 : ℕ))

/-- Giuga's conjecture in its Giuga-number form: no strong Giuga number exists. -/
def H2 : Prop :=
  ∀ n : ℕ, ¬ IsStrongGiuga n

-- Fermat's little theorem gives Giuga's congruence at primes (same argument as in the
-- reduction AgohGiuga.agoh_giuga.variants.giuga.R1).
lemma prime_dvd_sum_pow (p : ℕ) (hp : p.Prime) :
    p ∣ 1 + ∑ i ∈ Finset.Ioo 0 p, i ^ (p - 1 : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  have hsum : ∑ i ∈ Finset.Ioo 0 p, ((i ^ (p - 1 : ℕ) : ℕ) : ZMod p) =
      ∑ _i ∈ Finset.Ioo 0 p, (1 : ZMod p) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.cast_pow]
    rw [Finset.mem_Ioo] at hi
    have hi0 : (i : ZMod p) ≠ 0 := by
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd hi.1 h) (not_le_of_gt hi.2)
    exact ZMod.pow_card_sub_one_eq_one hi0
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioo, Nat.sub_zero]
  rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hp.one_le, ZMod.natCast_self]
end OMA.R_AgohGiuga_agoh_giuga_R1
end
-- STEP AgohGiuga.agoh_giuga.R1.H1
example : OMA.R_AgohGiuga_agoh_giuga_R1.H1 := by
  unfold OMA.R_AgohGiuga_agoh_giuga_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AgohGiuga.agoh_giuga.R1.H1
-- END AgohGiuga.agoh_giuga.R1

-- BEGIN AgohGiuga.agoh_giuga.R1.H1.R1
section

-- Reduction AgohGiuga.agoh_giuga.R1.H1.R1 of step AgohGiuga.agoh_giuga.R1.H1.
-- Credit: @Andyi955
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step is Kellner's equivalence, for each `n ≥ 2`, between Agoh's Bernoulli-number congruence
-- and Giuga's power-sum congruence. An equivalence splits into its two directions, and the two
-- directions are proved by different tools: Bernoulli side to arithmetic side goes through
-- von Staudt-Clausen, the reverse direction through Faulhaber's formula. So each direction is its
-- own step.

namespace OMA.R_AgohGiuga_agoh_giuga_R1_H1_R1

open AgohGiuga

/-- Agoh implies Giuga: a solution of `n * B.num + B.den = k * n ^ 2` forces `n` to divide
`1 + ∑_{i=1}^{n-1} i ^ (n - 1)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∃ k : ℤ, let B := bernoulli' (n - 1); n * B.num + B.den = k * n ^ 2) →
      n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1 : ℕ)

/-- Giuga implies Agoh: if `n` divides `1 + ∑_{i=1}^{n-1} i ^ (n - 1)` then Agoh's Bernoulli
congruence holds for `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1 : ℕ) →
      (∃ k : ℤ, let B := bernoulli' (n - 1); n * B.num + B.den = k * n ^ 2)
end OMA.R_AgohGiuga_agoh_giuga_R1_H1_R1
end
-- STEP AgohGiuga.agoh_giuga.R1.H1.R1.H1
example : OMA.R_AgohGiuga_agoh_giuga_R1_H1_R1.H1 := by
  unfold OMA.R_AgohGiuga_agoh_giuga_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AgohGiuga.agoh_giuga.R1.H1.R1.H1
-- STEP AgohGiuga.agoh_giuga.R1.H1.R1.H2
example : OMA.R_AgohGiuga_agoh_giuga_R1_H1_R1.H2 := by
  unfold OMA.R_AgohGiuga_agoh_giuga_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AgohGiuga.agoh_giuga.R1.H1.R1.H2
-- END AgohGiuga.agoh_giuga.R1.H1.R1

-- BEGIN AgohGiuga.agoh_giuga.R1.H2.R1
section

/-!
Reduction of step AgohGiuga.agoh_giuga.R1.H2 along Giuga's characterization of strong
Giuga numbers as Carmichael numbers satisfying the Giuga divisibility condition.
-/

-- Reduction AgohGiuga.agoh_giuga.R1.H2.R1 of step AgohGiuga.agoh_giuga.R1.H2
-- Splits the no-strong-Giuga-number statement along Giuga's characterization:
-- every strong Giuga number is Carmichael and satisfies the Giuga divisibility
-- condition; the remaining core is the squarefree Korselt plus Giuga condition.

namespace OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1

open AgohGiuga

-- Giuga (1950): every strong Giuga number is a Carmichael number.
def H1 : Prop :=
  ∀ n : ℕ, IsStrongGiuga n → IsCarmichael n

-- Giuga (1950): every strong Giuga number satisfies p ∣ (n / p - 1) for each prime factor p.
def H2 : Prop :=
  ∀ n : ℕ, IsStrongGiuga n → ∀ p ∈ n.primeFactors, p ∣ (n / p - 1)

-- Open arithmetic core: no composite squarefree integer satisfies both
-- Korselt's criterion and Giuga's divisibility condition.
def H3 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n →
    (∀ p ∈ n.primeFactors, (p - 1 : ℕ) ∣ (n - 1 : ℕ)) →
    (∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) → False
end OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1
end
-- STEP AgohGiuga.agoh_giuga.R1.H2.R1.H1
example : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1.H1 := by
  unfold OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AgohGiuga.agoh_giuga.R1.H2.R1.H1
-- STEP AgohGiuga.agoh_giuga.R1.H2.R1.H2
example : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1.H2 := by
  unfold OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AgohGiuga.agoh_giuga.R1.H2.R1.H2
-- END AgohGiuga.agoh_giuga.R1.H2.R1

-- BEGIN AgohGiuga.agoh_giuga.variants.giuga.R1
section

/-!
# Reduction of the Agoh-Giuga conjecture (Giuga's formulation)

Reduction `AgohGiuga.agoh_giuga.variants.giuga.R1` by `@hackoria`.
Splits Giuga's conjecture (1950) along Giuga's own characterization:
- `main` proves the prime direction directly via Fermat's Little Theorem and applies Korselt's criterion.
- `H1` (known, Giuga 1950): every strong Giuga number is a Carmichael number.
- `H2` (known, Giuga 1950): every strong Giuga number satisfies `p ∣ (n / p - 1)` for all prime `p ∣ n`.
- `H3` (open core): no composite squarefree integer satisfies both Korselt's and Giuga's divisibility conditions.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1

open AgohGiuga

-- Giuga (1950): every strong Giuga number is a Carmichael number.
def H1 : Prop :=
  ∀ n : ℕ, IsStrongGiuga n → IsCarmichael n

-- Giuga (1950): every strong Giuga number satisfies p | (n / p - 1) for every prime factor p.
def H2 : Prop :=
  ∀ n : ℕ, IsStrongGiuga n → ∀ p ∈ n.primeFactors, p ∣ (n / p - 1)

-- Open arithmetic core: no composite squarefree integer simultaneously satisfies
-- Korselt's condition (p - 1) | (n - 1) and Giuga's condition p | (n / p - 1) for all prime factors p.
def H3 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n →
    (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) →
    (∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) → False

lemma prime_dvd_sum_pow (p : ℕ) (hp : p.Prime) :
    p ∣ 1 + ∑ i ∈ Finset.Ioo 0 p, i ^ (p - 1 : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  have hsum : ∑ i ∈ Finset.Ioo 0 p, ((i ^ (p - 1 : ℕ) : ℕ) : ZMod p) =
      ∑ _i ∈ Finset.Ioo 0 p, (1 : ZMod p) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.cast_pow]
    rw [Finset.mem_Ioo] at hi
    have hi0 : (i : ZMod p) ≠ 0 := by
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd hi.1 h) (not_le_of_gt hi.2)
    exact ZMod.pow_card_sub_one_eq_one hi0
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioo, Nat.sub_zero]
  rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hp.one_le, ZMod.natCast_self]
end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1
end
-- STEP AgohGiuga.agoh_giuga.variants.giuga.R1.H1
example : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1.H1 := by
  unfold OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AgohGiuga.agoh_giuga.variants.giuga.R1.H1
-- STEP AgohGiuga.agoh_giuga.variants.giuga.R1.H2
example : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1.H2 := by
  unfold OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AgohGiuga.agoh_giuga.variants.giuga.R1.H2
-- END AgohGiuga.agoh_giuga.variants.giuga.R1

-- BEGIN AlgebraicNormality.irrational_algebraic_absolutely_normal.R1
section

-- Reduction AlgebraicNormality.irrational_algebraic_absolutely_normal.R1 of Normality of Irrational Algebraic Numbers — irrational algebraic absolutely normal
-- Credit: @sobrien032
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of absolute normality to integers and non-power bases

H1 is the rational-scaling case of Wall's theorem (1949): a nonzero rational multiple of a
number normal in base b is normal in base b. It reduces the problem from irrational algebraic
numbers to irrational algebraic integers, since some nonzero integer multiple of an algebraic
number is an algebraic integer.

H2 is the classical fact that normality in base b implies normality in every power base b ^ k.
Every base B at least 2 is a power c ^ j of a base c that is not itself a perfect power
(take the least such c), so H2 reduces the problem to bases that are not perfect powers.

H3 is the remaining open core: every irrational algebraic integer is normal in every base that
is not a perfect power.
-/

open AlgebraicNormality NormalNumber

namespace OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1

/-- Every base at least 2 is a power `c ^ j`, with `j ≥ 1`, of a base `c` that is not a perfect power. -/
private theorem exists_root_not_power {b : ℕ} (hb : 2 ≤ b) :
    ∃ c j : ℕ, 2 ≤ c ∧ 1 ≤ j ∧ (∀ d i : ℕ, 2 ≤ i → d ^ i ≠ c) ∧ c ^ j = b := by
  classical
  have hex : ∃ c, 2 ≤ c ∧ ∃ j, 1 ≤ j ∧ c ^ j = b := ⟨b, hb, 1, le_rfl, pow_one b⟩
  obtain ⟨hc2, j, hj, hcj⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, j, hc2, hj, ?_, hcj⟩
  intro d i hi hdi
  have hd2 : 2 ≤ d := by
    by_contra hd
    have hd' : d = 0 ∨ d = 1 := by omega
    rcases hd' with rfl | rfl
    · rw [zero_pow (by omega)] at hdi
      omega
    · rw [one_pow] at hdi
      omega
  have hlt : d < Nat.find hex := by
    calc d < d ^ 2 := by nlinarith
      _ ≤ d ^ i := Nat.pow_le_pow_right (by omega) hi
      _ = Nat.find hex := hdi
  exact Nat.find_min hex hlt
    ⟨hd2, i * j, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
      by rw [pow_mul, hdi, hcj]⟩

def H1 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x : ℝ) (r : ℚ), r ≠ 0 →
    IsNormalInBase b x → IsNormalInBase b ((r : ℝ) * x)

def H2 : Prop :=
  ∀ (b k : ℕ), 2 ≤ b → 1 ≤ k → ∀ x : ℝ,
    IsNormalInBase b x → IsNormalInBase (b ^ k) x

def H3 : Prop :=
  ∀ x : ℝ, IsIntegral ℤ x → Irrational x → ∀ b : ℕ, 2 ≤ b →
    (∀ c j : ℕ, 2 ≤ j → c ^ j ≠ b) → IsNormalInBase b x
end OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1
end
-- STEP AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H1
example : OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1.H1 := by
  unfold OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H1
-- STEP AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H2
example : OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1.H2 := by
  unfold OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H2
-- END AlgebraicNormality.irrational_algebraic_absolutely_normal.R1

-- BEGIN AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1
section

-- Reduction AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1 of Normality of Irrational Algebraic Numbers — irrational algebraic normal in some base
-- Credit: @GuillaumeBAUD-coder
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of normality in some integer base

H1 is Wall's theorem on rational affine changes in a fixed base.
See Theorem 1.3 in Airey, Jackson, and Mance, Descriptive Complexity in Cantor Series:
https://doi.org/10.1017/jsl.2021.77

H2 isolates the square roots of squarefree integers greater than one.
H3 asks for normality in some base for irrational algebraic integers of degree at least three.
Clearing denominators gives an algebraic integer, and completing the square handles degree two.
-/

open AlgebraicNormality NormalNumber Polynomial

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1

private theorem quadratic_as_affine_radical {x : ℝ}
    (hx : IsIntegral ℤ x) (hirr : Irrational x)
    (hdeg : (minpoly ℚ x).natDegree = 2) :
    ∃ (d : ℕ) (r s : ℚ), 2 ≤ d ∧ Squarefree d ∧ r ≠ 0 ∧
      x = (r : ℝ) * Real.sqrt (d : ℝ) + (s : ℝ) := by
  let p := minpoly ℤ x
  have hmonic : p.Monic := minpoly.monic hx
  have hdegZ : p.natDegree = 2 := by
    rw [← hmonic.natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, hdeg]
  have hcoeff : p.coeff 2 = 1 := by
    simpa only [hdegZ] using hmonic.coeff_natDegree
  let a := p.coeff 1
  let c := p.coeff 0
  have hp : p = C c + C a * X + X ^ 2 := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hdegZ]
    simp [Finset.sum_range_succ, hcoeff, a, c]
  have hp_eval : aeval x p = 0 := minpoly.aeval ℤ x
  rw [hp] at hp_eval
  have hroot : x ^ 2 + (a : ℝ) * x + (c : ℝ) = 0 := by
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at hp_eval
    change (c : ℝ) + (a : ℝ) * x + x ^ 2 = 0 at hp_eval
    linarith only [hp_eval]

  let z : ℝ := 2 * x + (a : ℝ)
  let D : ℤ := a ^ 2 - 4 * c
  have hz : Irrational z :=
    (hirr.natCast_mul (by decide : (2 : ℕ) ≠ 0)).add_intCast a
  have hdisc : z ^ 2 = (D : ℝ) := by
    dsimp only [z, D]
    push_cast
    nlinarith only [hroot]
  have hDreal : (0 : ℝ) < (D : ℝ) := hdisc ▸ sq_pos_of_ne_zero hz.ne_zero
  have hD : 0 < D := by exact_mod_cast hDreal
  have hDnat : 0 < D.toNat := by omega
  obtain ⟨d, m, hd, hm, hfactor, hfree⟩ := Nat.sq_mul_squarefree_of_pos hDnat
  have hfactorReal : (D : ℝ) = (m : ℝ) ^ 2 * (d : ℝ) := by
    calc
      (D : ℝ) = (D.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hD.le).symm
      _ = (m : ℝ) ^ 2 * (d : ℝ) := by exact_mod_cast hfactor.symm
  have hsquare : ((m : ℝ) * Real.sqrt (d : ℝ)) ^ 2 = (D : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hfactorReal]
  obtain ⟨q, hq, hzq⟩ :
      ∃ q : ℚ, q ≠ 0 ∧ z = (q : ℝ) * Real.sqrt (d : ℝ) := by
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hdisc.trans hsquare.symm) with h | h
    · exact ⟨m, hmQ, by simpa using h⟩
    · exact ⟨-(m : ℚ), neg_ne_zero.mpr hmQ, by simpa using h⟩
  have hrad : Irrational (Real.sqrt (d : ℝ)) :=
    (hzq ▸ hz).of_ratCast_mul q
  have hd2 : 2 ≤ d := by
    by_contra! hlt
    have hd1 : d = 1 := by omega
    exact hrad.ne_one (by simp [hd1])
  refine ⟨d, q / 2, -(a : ℚ) / 2, hd2, hfree, div_ne_zero hq (by norm_num), ?_⟩
  dsimp only [z] at hzq
  push_cast
  linarith only [hzq]

def H1 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x : ℝ) (r s : ℚ), r ≠ 0 →
    IsNormalInBase b x → IsNormalInBase b ((r : ℝ) * x + (s : ℝ))

def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → Squarefree d →
    ∃ b : ℕ, 2 ≤ b ∧ IsNormalInBase b (Real.sqrt (d : ℝ))

def H3 : Prop :=
  ∀ x : ℝ, IsIntegral ℤ x → Irrational x → 3 ≤ (minpoly ℚ x).natDegree →
    ∃ b : ℕ, 2 ≤ b ∧ IsNormalInBase b x
end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1
end
-- STEP AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1
example : OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1.H1 := by
  unfold OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1
-- END AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1

-- BEGIN AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1
section

-- Reduction AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1 of step AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1
-- Credit: @arjunkshah12345-hash
-- Splits Wall affine preservation into add-rational, mul-integer, and mul-reciprocal.

open NormalNumber

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1

def H1 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x : ℝ) (s : ℚ),
    IsNormalInBase b x → IsNormalInBase b (x + (s : ℝ))

def H2 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x : ℝ) (m : ℤ), m ≠ 0 →
    IsNormalInBase b x → IsNormalInBase b ((m : ℝ) * x)

def H3 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x : ℝ) (m : ℕ), m ≠ 0 →
    IsNormalInBase b x → IsNormalInBase b ((m : ℝ)⁻¹ * x)
end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1
end
-- STEP AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1.H1
example : OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1.H1 := by
  unfold OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1.H1
-- STEP AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1.H2
example : OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1.H2 := by
  unfold OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1.H2
-- STEP AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1.H3
example : OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1.H3 := by
  unfold OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1.H3
-- END AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H1.R1

-- BEGIN AlspachConjecture.alspach_conjecture.R1
section

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1

open SimpleGraph AlspachConjecture

-- Bryant, Horsley and Pettersson, arXiv:1204.3709, Lemma 2 (Balister),
-- specialised to odd orders. This is a finite verification.
def H1 : Prop :=
  ∀ (n : ℕ), Odd n → n ≤ 14 → ∀ m : Multiset ℕ,
    (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m

-- Theorem 3 of the same paper, specialised to large odd orders.
-- In its premise, the last conjunction gives the six ancestor-list conditions.
-- The first counts multiplicities, including repeated intermediate lengths.
def H2 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n →
    (∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = n.choose 2 →
      ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = a) →
    ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m

-- The restricted construction that occupies Sections 3 through 5.
-- Their proof treats at least two Hamilton cycles and at most one separately.
def H3 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ a : Multiset ℕ,
    (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = n.choose 2 →
    ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
     (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
     (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
     (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
     (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
     (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = a
end OMA.R_AlspachConjecture_alspach_conjecture_R1
end
-- STEP AlspachConjecture.alspach_conjecture.R1.H1
example : OMA.R_AlspachConjecture_alspach_conjecture_R1.H1 := by
  unfold OMA.R_AlspachConjecture_alspach_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AlspachConjecture.alspach_conjecture.R1.H1
-- END AlspachConjecture.alspach_conjecture.R1

-- BEGIN AlspachConjecture.alspach_conjecture.R1.H2.R1
section

/-! Reduction of the Bryant-Horsley ancestor-list transfer (R1.H2) to the
three-cycle triangle-join transfer lemma (H1, proved via OneDeg4 and TwoDeg4
edge-switching) and the complete ancestor-list transfer conditional on that
triangle-join lemma (H2, covering induction, small transfers, and uniform
cycle equalisation). -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H2_R1

open SimpleGraph Multiset AlspachConjecture

/-- Bryant-Horsley triangle-join transfer: given a cycle decomposition of K_n
containing cycles of lengths 3, a, b with 3 <= a, 3 + a <= b < n, and
3 + a + b <= n + 1, replace (3, a, b) by (3 + a, b). -/
def H1 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ (r : Multiset ℕ) (a b : ℕ),
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    (∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = 3 ::ₘ a ::ₘ b ::ₘ r) →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = (3 + a) ::ₘ b ::ₘ r

/-- Bryant-Horsley ancestor-list transfer (R1.H2) conditional on the
triangle-join transfer above. -/
def H2 : Prop :=
  (∀ (n : ℕ), Odd n → 15 ≤ n → ∀ (r : Multiset ℕ) (a b : ℕ),
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    (∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = 3 ::ₘ a ::ₘ b ::ₘ r) →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = (3 + a) ::ₘ b ::ₘ r) →
  ∀ (n : ℕ), Odd n → 15 ≤ n →
    (∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = n.choose 2 →
      ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = a) →
    ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m
end OMA.R_AlspachConjecture_alspach_conjecture_R1_H2_R1
end
-- STEP AlspachConjecture.alspach_conjecture.R1.H2.R1.H1
example : OMA.R_AlspachConjecture_alspach_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_AlspachConjecture_alspach_conjecture_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AlspachConjecture.alspach_conjecture.R1.H2.R1.H1
-- STEP AlspachConjecture.alspach_conjecture.R1.H2.R1.H2
example : OMA.R_AlspachConjecture_alspach_conjecture_R1_H2_R1.H2 := by
  unfold OMA.R_AlspachConjecture_alspach_conjecture_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AlspachConjecture.alspach_conjecture.R1.H2.R1.H2
-- END AlspachConjecture.alspach_conjecture.R1.H2.R1

-- ANC R AlspachConjecture.alspach_conjecture.R1.H3.R1
section

/-! Reduction of the odd-order ancestor-list construction (AlspachConjecture.alspach_conjecture.R1.H3)
via simultaneous strong induction over all orders n (odd K_n and even K_n - I), following
Bryant-Horsley-Pettersson (2014, arXiv:1204.3709):
- H1: Lemma 2 (base orders n <= 14, odd and even)
- H2: Theorem 3 (ancestor-list transfer for all n >= 15, odd and even)
- H3: Lemma 4 (ancestor lists with >= 2 Hamilton cycles for all n >= 15, odd and even)
- H4: Lemma 5 (ancestor lists with <= 1 Hamilton cycle for all n >= 15, odd and even, given n-1, n-2, n-3) -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1

open SimpleGraph AlspachConjecture
open scoped Classical

/-- Lemma 2 (Balister): cycle decompositions for all odd and even orders n <= 14. -/
def H1 : Prop :=
  (∀ (n : ℕ), Odd n → n ≤ 14 → ∀ m : Multiset ℕ,
    (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m) ∧
  (∀ (n : ℕ), Even n → n ≤ 14 →
    ∀ (I : (completeGraph (Fin n)).Subgraph), I.IsPerfectMatching →
    ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 - n / 2 →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m)

/-- Theorem 3 (Bryant-Horsley): ancestor-list transfer for all orders n >= 15 (odd and even). -/
def H2 : Prop :=
  ∀ (n : ℕ), 15 ≤ n →
    let budget := if Odd n then n.choose 2 else n.choose 2 - n / 2
    let realizes := fun m : Multiset ℕ =>
      (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m) ∧
      (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
          IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m)
    let ancestor := fun a : Multiset ℕ =>
      (a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
      (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
      (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
      (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
      (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
      (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)
    (∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = budget → ancestor a → realizes a) →
    ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = budget → realizes m

/-- Lemma 4 (BHP14 Sections 3 and 6): ancestor lists with at least two Hamilton cycles (n >= 15, odd and even). -/
def H3 : Prop :=
  ∀ (n : ℕ), 15 ≤ n →
    let budget := if Odd n then n.choose 2 else n.choose 2 - n / 2
    let realizes := fun m : Multiset ℕ =>
      (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m) ∧
      (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
          IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m)
    ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = budget → 2 ≤ a.count n →
      ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
      realizes a

/-- Lemma 5 (BHP14 Sections 4 and 5): ancestor lists with at most one Hamilton cycle (n >= 15, odd and even). -/
def H4 : Prop :=
  ∀ (n : ℕ), 15 ≤ n →
    let holds := fun k : ℕ =>
      let budget := if Odd k then k.choose 2 else k.choose 2 - k / 2
      ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ k) → m.sum = budget →
        (Odd k → ∃ C : Multiset (Cycle (completeGraph (Fin k))),
          IsCycleDecomposition (completeGraph (Fin k)) C ∧ lengths C = m) ∧
        (Even k → ∀ I : (completeGraph (Fin k)).Subgraph, I.IsPerfectMatching →
          ∃ C : Multiset (Cycle (completeGraph (Fin k) \ I.spanningCoe)),
            IsCycleDecomposition (completeGraph (Fin k) \ I.spanningCoe) C ∧ lengths C = m)
    holds (n - 1) → holds (n - 2) → holds (n - 3) →
    ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) →
      a.sum = (if Odd n then n.choose 2 else n.choose 2 - n / 2) → a.count n ≤ 1 →
      ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
      (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = a) ∧
      (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
          IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = a)
end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1
end

-- BEGIN AlspachConjecture.alspach_conjecture.R1.H3.R1.H1.R1
section

/-! Finite base cases for Alspach cycle decompositions. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H1_R1

open SimpleGraph Multiset AlspachConjecture
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Odd n → n ≤ 14 → ∀ m : Multiset ℕ,
    (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m

def H2 : Prop :=
  ∀ (n : ℕ), Even n → n ≤ 14 →
    ∀ (I : (completeGraph (Fin n)).Subgraph), I.IsPerfectMatching →
    ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 - n / 2 →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m
end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H1_R1
end
-- STEP AlspachConjecture.alspach_conjecture.R1.H3.R1.H1.R1.H1
example : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H1_R1.H1 := by
  unfold OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AlspachConjecture.alspach_conjecture.R1.H3.R1.H1.R1.H1
-- STEP AlspachConjecture.alspach_conjecture.R1.H3.R1.H1.R1.H2
example : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP AlspachConjecture.alspach_conjecture.R1.H3.R1.H1.R1.H2
-- END AlspachConjecture.alspach_conjecture.R1.H3.R1.H1.R1

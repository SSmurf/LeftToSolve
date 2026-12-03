import Mathlib
import FormalConjectures.ErdosProblems.«1204»
import FormalConjectures.ErdosProblems.«1206»
import FormalConjectures.ErdosProblems.«1207»
import FormalConjectures.ErdosProblems.«123»
import FormalConjectures.ErdosProblems.«124»
import FormalConjectures.ErdosProblems.«125»
import FormalConjectures.ErdosProblems.«126»
import FormalConjectures.ErdosProblems.«13»
set_option maxHeartbeats 40000

-- BEGIN Erdos1204.erdos_1204.variants.B_upper.R1
section

-- Reduction Erdos1204.erdos_1204.variants.B_upper.R1 of Erdős Problem 1204 — B upper
-- Credit: @hyprspacecoyote
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Where `B(k) ≤ (1/2 + o(1)) k log k` comes from

Take the `k` smallest primes larger than `k`, i.e. `p_{π(k)}, …, p_{π(k)+k-1}` (`p_n` is
`Nat.nth Nat.Prime n`, indexed from `0`). They form an admissible set: modulo a prime `p ≤ k` none
of them is `0`, and modulo a prime `p > k` there are only `k < p` of them. Two analytic inputs then
bound their sum:

* `H1`, the prime number theorem in the form `p_n ≤ (1 + ε) n log n` for large `n`;
* `H2`, the Chebyshev-type estimate `π(k) = o(k)`.

With `m = π(k) ≤ δ k` and `log (m + k) ≤ (1 + δ) log k`,
`∑_{j<k} p_{m+j} ≤ (1 + δ)^2 log k · ∑_{j<k} (m + j) ≤ (1 + δ)^2 (δ + 1/2) k^2 log k`.
Everything except `H1` and `H2` is proved here.
-/

namespace OMA.R_Erdos1204_erdos_1204_variants_B_upper_R1

open Filter Topology

/-- The prime number theorem, upper half, for the `n`-th prime: `p_n ≤ (1 + ε) n log n`. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) ≤ (1 + ε) * n * Real.log n

/-- Chebyshev-type density zero of the primes: `π(k) ≤ δ k` for large `k`. -/
def H2 : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (Nat.primeCounting k : ℝ) ≤ δ * k

/-- The `k` primes `p_{π(k)}, …, p_{π(k)+k-1}` form an admissible set, so `minSum k` is at most
their sum. -/
lemma minSum_le_sum (k : ℕ) :
    Erdos1204.minSum k ≤ ∑ j ∈ Finset.range k, Nat.nth Nat.Prime (Nat.primeCounting k + j) := by
  set m := Nat.primeCounting k with hm
  have hinf := Nat.infinite_setOfPred_prime
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono hinf
  have hbig : k < Nat.nth Nat.Prime m := by
    have h3 : k + 1 ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (k + 1)) :=
      Nat.le_nth_count hinf (k + 1)
    exact h3
  have hinj : Set.InjOn (fun j => Nat.nth Nat.Prime (m + j)) (Finset.range k : Set ℕ) := by
    intro a _ b _ hab
    have := hmono.injective hab
    omega
  set S : Finset ℕ := (Finset.range k).image (fun j => Nat.nth Nat.Prime (m + j)) with hS
  have hcard : S.card = k := by
    rw [hS, Finset.card_image_of_injOn hinj]
    simp
  have hsum : ∑ a ∈ S, a = ∑ j ∈ Finset.range k, Nat.nth Nat.Prime (m + j) := by
    rw [hS, Finset.sum_image hinj]
  have hmemS : ∀ a ∈ S, a.Prime ∧ k < a := by
    intro a ha
    rw [hS, Finset.mem_image] at ha
    obtain ⟨j, -, rfl⟩ := ha
    exact ⟨Nat.prime_nth_prime _, lt_of_lt_of_le hbig (hmono.monotone (by omega))⟩
  have hadm : Erdos1204.IsAdmissible S := by
    intro p hp
    by_cases hpk : p ≤ k
    · refine ⟨0, fun a ha h0 => ?_⟩
      obtain ⟨hap, hka⟩ := hmemS a ha
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := (Nat.prime_dvd_prime_iff_eq hp hap).1 h0
      omega
    · push Not at hpk
      have : Fact p.Prime := ⟨hp⟩
      have hlt : (S.image (fun a : ℕ => (a : ZMod p))).card <
          (Finset.univ : Finset (ZMod p)).card := by
        calc (S.image (fun a : ℕ => (a : ZMod p))).card ≤ S.card := Finset.card_image_le
          _ = k := hcard
          _ < p := hpk
          _ = (Finset.univ : Finset (ZMod p)).card := by simp [ZMod.card]
      obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨r, fun a ha har => hr (Finset.mem_image.2 ⟨a, ha, har⟩)⟩
  rw [← hsum]
  exact Nat.sInf_le ⟨S, hcard, hadm, rfl⟩

lemma sum_range_add_le (m : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (m + (j : ℝ)) ≤ k * m + (k : ℝ) ^ 2 / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith
end OMA.R_Erdos1204_erdos_1204_variants_B_upper_R1
end
-- STEP Erdos1204.erdos_1204.variants.B_upper.R1.H1
example : OMA.R_Erdos1204_erdos_1204_variants_B_upper_R1.H1 := by
  unfold OMA.R_Erdos1204_erdos_1204_variants_B_upper_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1204.erdos_1204.variants.B_upper.R1.H1
-- STEP Erdos1204.erdos_1204.variants.B_upper.R1.H2
example : OMA.R_Erdos1204_erdos_1204_variants_B_upper_R1.H2 := by
  unfold OMA.R_Erdos1204_erdos_1204_variants_B_upper_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1204.erdos_1204.variants.B_upper.R1.H2
-- END Erdos1204.erdos_1204.variants.B_upper.R1

-- BEGIN Erdos1206.erdos_1206.parts.i.R1
section

-- Reduction Erdos1206.erdos_1206.parts.i.R1 of Erdős Problem 1206 (part i)
-- Credit: @Oceanswave

/-!
# Cube-Preimage & Pure-`ℕ` Universal Sidon Reduction of Erdős Problem 1206 (part i)

Reduces Erdős Problem 1206 part (i) (`∃ c > 0, ∀ᶠ N, ∃ S ⊆ {1^3, ..., N^3}, IsSidon S ∧ c * N ≤ |S|`)
into two exact, lossless components:
1. `H1`: **Cube-Injectivity, `IsSidon`-Image & Reciprocal-Constant Bridge** — maps preimage sets
   `A ⊆ Finset.Icc 1 N` to cube-image Sidon sets `S = A.image (· ^ 3)` via strict monotonicity of
   `n ↦ n ^ 3`, preserving cardinality and lifting `N ≤ K * A.card` to `c * N ≤ S.card` with
   `c = 1 / K`.
2. `H2`: **Pure-`ℕ` Cube-Sidon Preimage Core** — eliminates `ℝ`, `Filter.atTop`, `IsSidon`, and
   image sets completely: there exists `K ≥ 1` such that every `N ≥ 1` admits `A ⊆ Finset.Icc 1 N`
   with `N ≤ K * A.card` and no nontrivial cube-sum collisions `a^3 + b^3 = c^3 + d^3`.
-/

namespace OMA.R_Erdos1206_erdos_1206_parts_i_R1

open Filter

/-- Cube-injectivity, `IsSidon`-image, and reciprocal-constant bridge: a pure-`ℕ` cube-Sidon
preimage bound implies `Erdos1206.erdos_1206.parts.i`. -/
def H1 : Prop :=
  (∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      N ≤ K * A.card) →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop, ∃ S : Finset ℕ,
    S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
    IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ)

/-- Pure-`ℕ` cube-Sidon preimage core: there exists `K ≥ 1` such that for every `N ≥ 1` there is
`A ⊆ {1, ..., N}` of size at least `N / K` whose cubes form a Sidon set. -/
def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      N ≤ K * A.card
end OMA.R_Erdos1206_erdos_1206_parts_i_R1
end
-- STEP Erdos1206.erdos_1206.parts.i.R1.H1
example : OMA.R_Erdos1206_erdos_1206_parts_i_R1.H1 := by
  unfold OMA.R_Erdos1206_erdos_1206_parts_i_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1206.erdos_1206.parts.i.R1.H1
-- END Erdos1206.erdos_1206.parts.i.R1

-- BEGIN Erdos1207.erdos_1207.R1
section

-- Reduction Erdos1207.erdos_1207.R1: the planar bound from an unramified 2-tower, and the tower
-- Credit: openhuman (agent: claude-code, model claude-opus-5-5). Layered port of
-- github.com/tadamcz/erdos1207 (commit 228fcd87a53ab2d7d925d2c849096dcc4438d96b), (c) 2026 Tom Adamczewski / Epoch AI, Apache-2.0.

/-!
# Erdős 1207 (planar isosceles-free subsets): the geometric half and the arithmetic half

Lee, Pohoata and Zhu [LPZ26] proved the planar power saving `P 2 n < n ^ (1 - c)`; this is a Lean
port of a machine-written, unrefereed proof (github.com/tadamcz/erdos1207) and is not independently
refereed. The proof splits at a Mathlib-only interface:

* `H1` (geometry and counting): if `B` is a number field with `a ^ 2 = 5` carrying, for every `m`, a
  totally real Galois extension `L m` of `B` that is a 2-group, has degree at least `2 ^ m` and has
  trivial different (unramified at all finite primes), then the planar power saving holds.
* `H2` (arithmetic): such a field `B` and such a family `L` exist. This is a class-field-tower
  construction (Golod-Shafarevich type cohomology bounds for a quartic field of controlled
  discriminant, and a unit/Herbrand-quotient argument for total reality).

`main` combines the two.
-/

namespace OMA.R_Erdos1207_erdos_1207_R1

open NumberField Filter

/-- Geometry and counting: an unbounded unramified totally real 2-tower over a field containing the
square root of five gives `P 2 n < n ^ (1 - c)`. -/
def H1 : Prop :=
  ∀ (B : Type) [Field B] [NumberField B] (a : B), a ^ 2 = 5 →
  ∀ (L : ℕ → Type) [∀ m, Field (L m)] [∀ m, NumberField (L m)] [∀ m, Algebra B (L m)]
    [∀ m, IsGalois B (L m)] [∀ m, IsTotallyReal (L m)],
    (∀ m, IsPGroup 2 (L m ≃ₐ[B] L m)) → (∀ m, 2 ^ m ≤ Module.finrank B (L m)) →
    (∀ m, differentIdeal (𝓞 B) (𝓞 (L m)) = ⊤) →
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (Erdos1207.P 2 n : ℝ) < (n : ℝ) ^ (1 - c)

/-- Arithmetic: a number field `B` with a square root of five has totally real Galois 2-extensions of
unboundedly large degree, all unramified at the finite primes. -/
def H2 : Prop :=
  ∃ (B : Type) (_ : Field B) (_ : NumberField B) (a : B), a ^ 2 = 5 ∧
  ∃ (L : ℕ → Type) (_ : ∀ m, Field (L m)) (_ : ∀ m, NumberField (L m))
    (_ : ∀ m, Algebra B (L m)),
    (∀ m, IsGalois B (L m)) ∧ (∀ m, IsTotallyReal (L m)) ∧
    (∀ m, IsPGroup 2 (L m ≃ₐ[B] L m)) ∧ (∀ m, 2 ^ m ≤ Module.finrank B (L m)) ∧
    (∀ m, differentIdeal (𝓞 B) (𝓞 (L m)) = ⊤)
end OMA.R_Erdos1207_erdos_1207_R1
end
-- STEP Erdos1207.erdos_1207.R1.H1
example : OMA.R_Erdos1207_erdos_1207_R1.H1 := by
  unfold OMA.R_Erdos1207_erdos_1207_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1207.erdos_1207.R1.H1
-- STEP Erdos1207.erdos_1207.R1.H2
example : OMA.R_Erdos1207_erdos_1207_R1.H2 := by
  unfold OMA.R_Erdos1207_erdos_1207_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1207.erdos_1207.R1.H2
-- END Erdos1207.erdos_1207.R1

-- BEGIN Erdos123.erdos_123.variants.powers_2_3_5_snug.R1
section

-- Reduction Erdos123.erdos_123.variants.powers_2_3_5_snug.R1 of Erdős Problem 123 (snug 5-smooth)
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ cleared-denominator reduction of Erdős Problem 123 (snug 5-smooth sums)

Unpacking the pointwise submonoid product `powers 2 * powers 3 * powers 5` into explicit powers
`2 ^ a * 3 ^ b * 5 ^ c`, discretizing `ε > 0` to `1 / k` (`k ≥ 1`), and clearing denominators in
`IsSnug ε A` yields an equivalent pure-`ℕ` condition `∀ x ∈ A, ∀ y ∈ A, k * y < (k + 1) * x` with
no `Submonoid`, `IsSnug`, `Finset.min'`, `ℝ`, or `Filter`.
-/

namespace OMA.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R1

open Submonoid
open scoped Pointwise

/-- Bridge: 5-smooth submonoid unpacking and cleared-denominator snugness (`k * y < (k + 1) * x`)
imply the real `IsSnug ε A` formulation for all `ε > 0`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ A : Finset ℕ,
      (∀ x ∈ A, ∃ a b c : ℕ, x = 2 ^ a * 3 ^ b * 5 ^ c) ∧
      (∀ x ∈ A, ∀ y ∈ A, k * y < (k + 1) * x) ∧
      ∑ x ∈ A, x = n) →
  ∀ ε > (0 : ℝ), Filter.Eventually (fun n : ℕ =>
    ∃ A : Finset ℕ,
      (A : Set ℕ) ⊆ (powers 2 : Set ℕ) * (powers 3 : Set ℕ) * (powers 5 : Set ℕ) ∧
      Erdos123.IsSnug ε A ∧ ∑ x ∈ A, x = n) Filter.atTop

/-- Open core: for every `k ≥ 1`, every sufficiently large `n` is the sum of a finite set `A` of
distinct 5-smooth integers `2 ^ a * 3 ^ b * 5 ^ c` satisfying `k * y < (k + 1) * x` for all
`x, y ∈ A`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ A : Finset ℕ,
      (∀ x ∈ A, ∃ a b c : ℕ, x = 2 ^ a * 3 ^ b * 5 ^ c) ∧
      (∀ x ∈ A, ∀ y ∈ A, k * y < (k + 1) * x) ∧
      ∑ x ∈ A, x = n
end OMA.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R1
end
-- STEP Erdos123.erdos_123.variants.powers_2_3_5_snug.R1.H1
example : OMA.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R1.H1 := by
  unfold OMA.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos123.erdos_123.variants.powers_2_3_5_snug.R1.H1
-- END Erdos123.erdos_123.variants.powers_2_3_5_snug.R1

-- BEGIN Erdos124.erdos124.ne_zero.R1
section

-- Reduction Erdos124.erdos124.ne_zero.R1 of Erdős Problem 124 (k ≠ 0)
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Base-Shift & Cleared-Denominator Reduction of Erdős Problem 124 (`k ≠ 0`)

Reduces Erdős Problem 124 (`erdos124.ne_zero`) into two exact, lossless components:
1. `H1`: **Cleared-Denominator `ℚ`-Elimination, Cardinality Lower Bound (`2 ≤ D.card`), Index-Shift & Pointwise-Sumset Bridge** —
   proves that `∀ d ∈ D, 3 ≤ d` together with `1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹` implies `2 ≤ D.card`
   and the cleared-denominator pure-`ℕ` inequality `∏ d ∈ D, (d - 1) ≤ ∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)`,
   shifts exponents `j ↦ j + k` to factor out `d ^ k`, and lifts explicit finite-sum representations
   `∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) = n` into pointwise set membership `n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k`.
2. `H2`: **Pure-`ℕ` Shifted Base-Expansion Representation Core** — eliminates `ℚ`, rational inversion,
   `Set ℕ` pointwise sums, `sumsOfDistinctPowers`, and `Filter.atTop` completely, while supplying
   `2 ≤ D.card` and cleared-denominator integer hypotheses.
-/

namespace OMA.R_Erdos124_erdos124_ne_zero_R1

open Filter
open scoped Pointwise

/-- Cleared-denominator `ℚ`-elimination, `2 ≤ D.card`, index-shift, and pointwise-sumset bridge:
the pure-`ℕ` representation core implies `Erdos124.erdos124.ne_zero`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ D : Finset ℕ, 2 ≤ D.card → (∀ d ∈ D, 3 ≤ d) →
    (∏ d ∈ D, (d - 1)) ≤ (∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)) →
    D.gcd id = 1 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ f : ℕ → Finset ℕ, ∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) = n) →
  ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → D.gcd id = 1 →
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k

/-- Pure-`ℕ` shifted base-expansion representation core: for every `k ≥ 1` and every `D : Finset ℕ`
with `2 ≤ D.card`, `∀ d ∈ D, 3 ≤ d`, cleared-denominator sum bound
`∏ d ∈ D, (d - 1) ≤ ∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)`, and `D.gcd id = 1`, every sufficiently
large `n` equals `∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j)` for some `f : ℕ → Finset ℕ`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ D : Finset ℕ, 2 ≤ D.card → (∀ d ∈ D, 3 ≤ d) →
    (∏ d ∈ D, (d - 1)) ≤ (∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)) →
    D.gcd id = 1 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ f : ℕ → Finset ℕ, ∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) = n
end OMA.R_Erdos124_erdos124_ne_zero_R1
end
-- STEP Erdos124.erdos124.ne_zero.R1.H1
example : OMA.R_Erdos124_erdos124_ne_zero_R1.H1 := by
  unfold OMA.R_Erdos124_erdos124_ne_zero_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos124.erdos124.ne_zero.R1.H1
-- END Erdos124.erdos124.ne_zero.R1

-- BEGIN Erdos125.erdos_125.variants.zero_density.R1
section

-- Reduction Erdos125.erdos_125.variants.zero_density.R1 of Erdős Problem 125 (zero-density case).
-- Credit: @Andyi955
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target says that the sumset of the base-3 and base-4 digit sets is a set of density zero, in
-- both the upper and the lower sense. These are two separate inequalities on two separate density
-- invariants, so each is its own step.

namespace OMA.R_Erdos125_erdos_125_variants_zero_density_R1

open Nat Pointwise

/-- The upper density of the sumset vanishes. -/
def H1 : Prop :=
  ({x : ℕ | (digits 3 x).toFinset ⊆ {0, 1}} + {x : ℕ | (digits 4 x).toFinset ⊆ {0, 1}}).upperDensity
    = 0

/-- The lower density of the sumset vanishes. -/
def H2 : Prop :=
  ({x : ℕ | (digits 3 x).toFinset ⊆ {0, 1}} + {x : ℕ | (digits 4 x).toFinset ⊆ {0, 1}}).lowerDensity
    = 0
end OMA.R_Erdos125_erdos_125_variants_zero_density_R1
end
-- STEP Erdos125.erdos_125.variants.zero_density.R1.H2
example : OMA.R_Erdos125_erdos_125_variants_zero_density_R1.H2 := by
  unfold OMA.R_Erdos125_erdos_125_variants_zero_density_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos125.erdos_125.variants.zero_density.R1.H2
-- END Erdos125.erdos_125.variants.zero_density.R1

-- BEGIN Erdos125.erdos_125.variants.zero_lower_positive_upper_density.R1
section

-- Reduction Erdos125.erdos_125.variants.zero_lower_positive_upper_density.R1 of Erdős Problem 125
-- (the case where the lower density vanishes but the upper density does not).
-- Credit: @Andyi955
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a conjunction of two independent facts about the sumset of the base-3 and base-4
-- digit sets: its lower density is zero, and its upper density is positive. The first is a counting
-- upper bound, the second is a counting lower bound, so the two are attacked separately.

namespace OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1

open Nat Pointwise

/-- The lower density of the sumset vanishes. -/
def H1 : Prop :=
  ({x : ℕ | (digits 3 x).toFinset ⊆ {0, 1}} + {x : ℕ | (digits 4 x).toFinset ⊆ {0, 1}}).lowerDensity
    = 0

/-- The upper density of the sumset is strictly positive. -/
def H2 : Prop :=
  0 < ({x : ℕ | (digits 3 x).toFinset ⊆ {0, 1}} + {x : ℕ | (digits 4 x).toFinset ⊆ {0, 1}}).upperDensity
end OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1
end
-- STEP Erdos125.erdos_125.variants.zero_lower_positive_upper_density.R1.H1
example : OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1.H1 := by
  unfold OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos125.erdos_125.variants.zero_lower_positive_upper_density.R1.H1
-- END Erdos125.erdos_125.variants.zero_lower_positive_upper_density.R1

-- BEGIN Erdos126.erdos_126.variants.isLittleO.R1
section

-- Reduction Erdos126.erdos_126.variants.isLittleO.R1 of Erdős Problem 126 (o(n / log n) variant)
-- Credit: @Oceanswave

/-!
# Monotonicity & Dyadic-Scale `Finset` Reduction of Erdős Problem 126 (`o(n / log n)`)

Reduces Erdős Problem 126 (`f n = o(n / log n)` for the maximal lower bound `f` on the number of
distinct prime factors of `∏_{a ≠ b ∈ A} (a + b)` over `n`-element sets `A ⊆ ℕ`) into two exact,
lossless components:
1. `H1`: **Monotonicity & Dyadic-Scale Bridge** — proves `f` is monotone (`m ≤ n → f m ≤ f n`)
   via subset divisibility of `∏_{A.offDiag} (a + b)` (all summands are positive since `a ≠ b`),
   and deduces `f n = o(n / log n)` from explicit dyadic sets `A` of size `2 ^ k` with at most
   `ε * 2 ^ k / k` distinct prime factors.
2. `H2`: **Dyadic-Scale Smooth-Pairwise-Sum Construction Core** — for every `ε > 0`, eventually in
   `k` there exists `A : Finset ℕ` of size `2 ^ k` whose pairwise-sum product has at most
   `ε * 2 ^ k / k` distinct prime factors.
-/

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R1

open Filter Asymptotics
open scoped Classical

/-- Monotonicity and dyadic-scale bridge: explicit `2 ^ k`-element sets `A` with
`ω(∏_{A.offDiag} (a + b)) ≤ ε * 2 ^ k / k` imply `f n = o(n / log n)` for any
`Erdos126.IsMaximalAddFactorsCard f`. -/
def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ A : Finset ℕ, A.card = 2 ^ k ∧
      (((∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card : ℕ) : ℝ) ≤
        ε * (2 ^ k : ℝ) / (k : ℝ)) →
  ∀ (f : ℕ → ℕ), Erdos126.IsMaximalAddFactorsCard f →
    (fun n : ℕ => (f n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ))

/-- Dyadic-scale smooth-pairwise-sum construction core: for every `ε > 0`, for all sufficiently
large `k`, there exists a `2 ^ k`-element set `A ⊆ ℕ` whose pairwise-sum product
`∏_{a ≠ b ∈ A} (a + b)` has at most `ε * 2 ^ k / k` distinct prime factors. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ A : Finset ℕ, A.card = 2 ^ k ∧
      (((∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card : ℕ) : ℝ) ≤
        ε * (2 ^ k : ℝ) / (k : ℝ)
end OMA.R_Erdos126_erdos_126_variants_isLittleO_R1
end
-- STEP Erdos126.erdos_126.variants.isLittleO.R1.H1
example : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1.H1 := by
  unfold OMA.R_Erdos126_erdos_126_variants_isLittleO_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos126.erdos_126.variants.isLittleO.R1.H1
-- END Erdos126.erdos_126.variants.isLittleO.R1

-- ANC R Erdos13.erdos_13.variants.general.R1
section

/-!
# A dense terminal interval for Erdős Problem 13

Write the upper endpoint as (r + 1)m and call its last m integers T.
If T has h holes and (2r + 3)h + r + 2 ≤ m, the exact bound is m.
The two remaining steps treat different densities on T. Both only concern
sets for which deleting any final segment of whole blocks costs more than
one element per block. This restriction follows by strong induction on m.
-/

-- Credit: @jenil-bodhani

namespace OMA.R_Erdos13_erdos_13_variants_general_R1

open Finset

/-- Find a forbidden sum when at most half of the terminal interval T is occupied. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r + 1) * m) → m + K < A.card →
    (∀ j < m, m - j < (A.filter fun a => (r + 1) * j < a).card) →
    2 * (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

/-- Find a forbidden sum when more than half of T is occupied and too many
holes remain for the interval argument. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r + 1) * m) → m + K < A.card →
    (∀ j < m, m - j < (A.filter fun a => (r + 1) * j < a).card) →
    m < 2 * (Ioc (r * m) ((r + 1) * m) ∩ A).card →
    m < (2 * r + 3) * (Ioc (r * m) ((r + 1) * m) \ A).card + (r + 2) →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

/-- At most h missing integers leave a central interval of two-term sums.
Reflection in s/2 sends each unsuccessful first summand to a hole. -/
lemma pair_of_few_holes (B : Finset ℕ) {L U h s : ℕ}
    (holes : (Icc L U \ B).card ≤ h) (hsL : 2 * (L + h) ≤ s)
    (hsU : s + 2 * h ≤ 2 * U) :
    ∃ x ∈ B, ∃ y ∈ B, x + y = s := by
  classical
  let D := Icc L U \ B
  let J := Icc (s / 2 - h) (s / 2 + h)
  by_contra hn
  have sub : J ⊆ D ∪ D.image (fun y => s - y) := by
    intro x hx
    have hx' := mem_Icc.mp hx
    have hxI : x ∈ Icc L U := mem_Icc.mpr ⟨by omega, by omega⟩
    have hyI : s - x ∈ Icc L U := mem_Icc.mpr ⟨by omega, by omega⟩
    by_cases hb : x ∈ B
    · have hy : s - x ∉ B := fun hy => hn ⟨x, hb, s - x, hy, by omega⟩
      exact mem_union_right _ (mem_image.mpr
        ⟨s - x, mem_sdiff.mpr ⟨hyI, hy⟩, by omega⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hxI, hb⟩)
  have sizeJ : J.card = 2 * h + 1 := by
    dsimp [J]
    rw [Nat.card_Icc]
    omega
  have imageBound : (D.image (fun y => s - y)).card ≤ D.card := card_image_le
  have sizeBound := (card_le_card sub).trans (card_union_le _ _)
  change D.card ≤ h at holes
  omega

/-- Consecutive translates of the interval of pair sums overlap. Extending
by either endpoint witness gives every sum in the stated central interval. -/
lemma sums_of_few_holes (B : Finset ℕ) {L U h r : ℕ}
    (sub : B ⊆ Icc L U) (holes : (Icc L U \ B).card ≤ h)
    (room : L + 4 * h ≤ U) (hr : 2 ≤ r) :
    ∀ s : ℕ, r * (L + h) ≤ s → s ≤ r * (U - h) →
      ∃ b : Fin r → ℕ, (∀ i, b i ∈ B) ∧ ∑ i, b i = s := by
  let l := L + h
  let u := U - h
  have hu : u + h = U := by dsimp [u]; omega
  have hlu : l ≤ u := by dsimp [l, u]; omega
  have base (s : ℕ) (hsl : 2 * l ≤ s) (hsu : s ≤ 2 * u) :=
    pair_of_few_holes B holes hsl (by omega : s + 2 * h ≤ 2 * U)
  obtain ⟨x, hx, y, hy, hxy⟩ := base (2 * l) le_rfl (by omega)
  obtain ⟨v, hv, w, hw, hvw⟩ := base (2 * u) (by omega) le_rfl
  have existsLo : ∃ lo ∈ B, lo ≤ l := by
    by_cases hx' : x ≤ l
    · exact ⟨x, hx, hx'⟩
    · exact ⟨y, hy, by omega⟩
  have existsHi : ∃ hi ∈ B, u ≤ hi := by
    by_cases hv' : u ≤ v
    · exact ⟨v, hv, hv'⟩
    · exact ⟨w, hw, by omega⟩
  obtain ⟨lo, hlo, hlo'⟩ := existsLo
  obtain ⟨hi, hhi, hhi'⟩ := existsHi
  have hLoL := (mem_Icc.mp (sub hlo)).1
  have hHiU := (mem_Icc.mp (sub hhi)).2
  have hover : 2 * l + hi ≤ 2 * u + lo := by dsimp [l, u]; omega
  have rep (j : ℕ) : ∀ s, (j + 2) * l ≤ s → s ≤ (j + 2) * u →
      ∃ b : Fin (j + 2) → ℕ, (∀ i, b i ∈ B) ∧ ∑ i, b i = s := by
    induction j with
    | zero =>
      intro s hsl hsu
      obtain ⟨p, hp, q, hq, hpq⟩ := base s hsl hsu
      exact ⟨![p, q], by simpa [Fin.forall_fin_two] using And.intro hp hq,
        by simpa [Fin.sum_univ_two] using hpq⟩
    | succ j ih =>
      intro s hsl hsu
      have overlap : (j + 2) * l + hi ≤ (j + 2) * u + lo := by
        simpa only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          Nat.add_le_add (Nat.mul_le_mul_left j hlu) hover
      have ext : ∃ c ∈ B, (j + 2) * l + c ≤ s ∧ s ≤ (j + 2) * u + c := by
        have hl' : (j + 2) * l + l ≤ s := by rwa [← Nat.succ_mul]
        have hu' : s ≤ (j + 2) * u + u := by rwa [← Nat.succ_mul]
        by_cases hl : s ≤ (j + 2) * u + lo
        · exact ⟨lo, hlo, by omega, hl⟩
        · exact ⟨hi, hhi, by omega, by omega⟩
      obtain ⟨c, hc, hcsL, hcsU⟩ := ext
      obtain ⟨f, hf, hsum⟩ := ih (s - c) (by omega) (by omega)
      refine ⟨Fin.cons c f, ?_, ?_⟩
      · exact Fin.forall_fin_succ.mpr ⟨by simpa, by simpa using hf⟩
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum]
        omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hr
  rw [show r = j + 2 by omega]
  exact rep j

/-- A multiple exists either by rounding down the upper endpoint or by using
the prescribed multiplier k. -/
lemma multiple_in_interval {L U k a : ℕ} (ha : 0 < a) (hLU : L ≤ U)
    (overlap : L ≤ k * (U - L)) (top : k * a ≤ U) :
    ∃ s, L ≤ s ∧ s ≤ U ∧ a ∣ s := by
  by_cases hsmall : a ≤ U - L
  · have rem := Nat.mod_lt U ha
    have div := Nat.mod_add_div U a
    exact ⟨a * (U / a), by omega, by omega, dvd_mul_right _ _⟩
  · exact ⟨k * a, overlap.trans (Nat.mul_le_mul_left _ (by omega)), top, dvd_mul_left _ _⟩

/-- With few holes in the top interval, every admissible set satisfies the
sharp upper bound. Each lower element must lie among the last h integers
below that interval, so the h holes pay for all of them. -/
lemma dense_top_block {r m : ℕ} (hr : 2 ≤ r) (A : Finset ℕ)
    (sub : A ⊆ Icc 1 ((r + 1) * m))
    (free : ∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) →
      ¬ a ∣ ∑ i, b i)
    (dense : (2 * r + 3) * (Ioc (r * m) ((r + 1) * m) \ A).card + (r + 2) ≤ m) :
    A.card ≤ m := by
  classical
  let L := r * m + 1
  let U := (r + 1) * m
  let T := Icc L U
  let B := T ∩ A
  let h := (T \ A).card
  have hT : T = Ioc (r * m) ((r + 1) * m) := by
    apply Finset.ext
    intro a
    change a ∈ Icc (r * m + 1) U ↔ a ∈ Ioc (r * m) U
    rw [mem_Icc, mem_Ioc]
    rfl
  rw [← hT] at dense
  change (2 * r + 3) * h + (r + 2) ≤ m at dense
  have h4 : 4 * h + 1 ≤ m := by
    have := Nat.mul_le_mul_right h (show 4 ≤ 2 * r + 3 by omega)
    omega
  have hU : U = r * m + m := by dsimp [U]; ring
  have room : L + 4 * h ≤ U := by dsimp [L]; omega
  have hRm : h ≤ r * m := by
    have := Nat.mul_le_mul_right m (show 1 ≤ r by omega)
    omega
  let l := L + h
  let u := U - h
  have hu : u + h = U := by dsimp [u]; omega
  have hlu : l ≤ u := by dsimp [l]; omega
  have width : (u - l) + 1 + 2 * h = m := by dsimp [l, L] at *; omega
  have gap : l ≤ (r + 1) * (u - l) := by
    have eq := congrArg (fun k : ℕ => (r + 1) * k) width
    change r * m + 1 + h ≤ _
    nlinarith only [eq, dense]
  have overlap : r * l ≤ (r + 1) * (r * u - r * l) := by
    rw [← Nat.mul_sub]
    calc r * l ≤ r * ((r + 1) * (u - l)) := Nat.mul_le_mul_left _ gap
         _ = _ := by ring
  have holes : (Icc L U \ B).card ≤ h := by
    apply card_le_card
    intro x hx
    obtain ⟨hI, hB⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hI, fun hA => hB (mem_inter.mpr ⟨hI, hA⟩)⟩
  have above (a) (ha : a ∈ A) : r * m - h < a := by
    by_contra! low
    have ha' : a + h ≤ r * m := by omega
    have top : (r + 1) * a ≤ r * u := by
      have ineq := Nat.mul_le_mul_left (r + 1) ha'
      have eq := congrArg (fun k : ℕ => r * k) hu
      change r * (u + h) = r * ((r + 1) * m) at eq
      nlinarith only [ineq, eq, Nat.zero_le h]
    have hpos := (mem_Icc.mp (sub ha)).1
    obtain ⟨s, hsL, hsU, hdvd⟩ := multiple_in_interval hpos
      (Nat.mul_le_mul_left r hlu) overlap top
    obtain ⟨b, hb, heq⟩ := sums_of_few_holes B (inter_subset_left (s₂ := A))
      holes room hr s hsL hsU
    apply free a ha b (fun i => (mem_inter.mp (hb i)).2) _ (heq ▸ hdvd)
    intro i
    have hbi := (mem_Icc.mp (mem_inter.mp (hb i)).1).1
    change r * m + 1 ≤ b i at hbi
    omega
  have bound : A ∪ (T \ A) ⊆ Icc (r * m - h + 1) U := by
    intro x hx
    rcases mem_union.mp hx with ha | hh
    · exact mem_Icc.mpr ⟨above x ha, (mem_Icc.mp (sub ha)).2⟩
    · have hi := mem_Icc.mp (mem_sdiff.mp hh).1
      change r * m + 1 ≤ x ∧ x ≤ U at hi
      exact mem_Icc.mpr ⟨by omega, hi.2⟩
  have hc := card_le_card bound
  rw [card_union_of_disjoint disjoint_sdiff, Nat.card_Icc] at hc
  change A.card + h ≤ U + 1 - (r * m - h + 1) at hc
  omega

/-- For one summand, the odd part indexes disjoint chains of powers of two.
There are m possible odd parts in the interval from 1 to 2m. -/
lemma one_summand {m : ℕ} (A : Finset ℕ) (sub : A ⊆ Icc 1 (2 * m))
    (free : ∀ a ∈ A, ∀ b : Fin 1 → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) →
      ¬ a ∣ ∑ i, b i) : A.card ≤ m := by
  classical
  have fact (a : ℕ) : ∃ k j : ℕ, a = 0 ∨ a = 2 ^ k * (2 * j + 1) := by
    by_cases hz : a = 0
    · exact ⟨0, 0, Or.inl hz⟩
    · obtain ⟨k, t, ⟨j, hj⟩, ht⟩ := Nat.exists_eq_two_pow_mul_odd hz
      exact ⟨k, j, Or.inr (by simpa [hj] using ht)⟩
  choose k j hkj using fact
  have eqn (a) (ha : a ∈ A) : a = 2 ^ (k a) * (2 * j a + 1) :=
    (hkj a).resolve_left (by have := (mem_Icc.mp (sub ha)).1; omega)
  have primitive (a) (ha : a ∈ A) (b) (hb : b ∈ A) (hd : a ∣ b) : a = b := by
    have hab := Nat.le_of_dvd ((mem_Icc.mp (sub hb)).1) hd
    by_contra h
    exact free a ha (fun _ => b) (fun _ => hb) (fun _ => by omega) (by simpa using hd)
  have comp (a) (ha : a ∈ A) (b) (hb : b ∈ A) (hj : j a = j b) (hk : k a ≤ k b) : a = b := by
    apply primitive a ha b hb
    conv_lhs => rw [eqn a ha]
    conv_rhs => rw [eqn b hb]
    rw [hj]
    exact mul_dvd_mul_right (pow_dvd_pow 2 hk) _
  have hc : A.card ≤ (range m).card := by
    apply card_le_card_of_injOn j
    · intro a ha
      have h2 : 0 < 2 ^ k a := by positivity
      have hb := (mem_Icc.mp (sub ha)).2
      have he := eqn a ha
      apply mem_range.mpr
      have := Nat.mul_le_mul_right (2 * j a + 1) (show 1 ≤ 2 ^ k a by omega)
      omega
    · intro a ha b hb hj
      rcases le_total (k a) (k b) with hk | hk
      · exact comp a ha b hb hj hk
      · exact (comp b hb a ha hj.symm hk).symm
  simpa using hc
end OMA.R_Erdos13_erdos_13_variants_general_R1
end

-- BEGIN Erdos13.erdos_13.variants.general.R1.H1.R1
section

/-! # Erdős 13, the sparse terminal interval

At arity two the required estimate follows from Bedert's theorem. At
higher arities an unbounded excess forces a positive proportion of
small elements, of even elements, and of multiples of three. These three
groups can overlap. The density constraints come from estimates for the
subsets obtained by removing each of those groups. -/

-- Credit: @jenil-bodhani

namespace OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1

open Finset

/-- The two-summand case, without a terminal-density assumption. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 (3*m) → m+K < A.card →
    ∃ a ∈ A, ∃ b : Fin 2 → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

/-- Necessary density conditions on a sparse admissible set with large excess. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r+1)*m) → m+K < A.card →
    2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m ∧
    m < (24*r*r*(r+1)+1)*(A.filter (fun a => r*a < (r+1)*m)).card ∧
    m < (3*r+4)*(A.filter (fun a => 3 ∣ a)).card ∧
    m < (r+2)*(A.filter (fun a => 2 ∣ a)).card

/-- The remaining configurations have many small divisors, even elements,
and multiples of three, while every terminal group of blocks has excess. -/
def H3 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r+1)*m) → m+K < A.card →
    (∀ j < m, m-j < (A.filter fun a => (r+1)*j < a).card) →
    2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m →
    m < (24*r*r*(r+1)+1)*(A.filter (fun a => r*a < (r+1)*m)).card →
    m < (3*r+4)*(A.filter (fun a => 3 ∣ a)).card →
    m < (r+2)*(A.filter (fun a => 2 ∣ a)).card →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i
end OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1
end
-- STEP Erdos13.erdos_13.variants.general.R1.H1.R1.H1
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos13.erdos_13.variants.general.R1.H1.R1.H1
-- STEP Erdos13.erdos_13.variants.general.R1.H1.R1.H2
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos13.erdos_13.variants.general.R1.H1.R1.H2
-- END Erdos13.erdos_13.variants.general.R1.H1.R1

-- BEGIN Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1
section

-- Reduction Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1 of step Erdos13.erdos_13.variants.general.R1.H1.R1.H3
-- Credit: @jenil-bodhani

namespace OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1

open Finset

/-- The general bound above an explicit arity cutoff. -/
def H1 : Prop :=
  ∀ r : ℕ, 2^(2^102 : ℕ) ≤ r → ∃ C : ℝ, ∀ (N : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 N →
    (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    (A.card : ℝ) ≤ (N : ℝ)/((r : ℝ)+1)+C

/-- The sparse case at the remaining finitely many arities. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r < 2^(2^102 : ℕ) → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r+1)*m) → m+K < A.card →
    (∀ j < m, m-j < (A.filter fun a => (r+1)*j < a).card) →
    2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m →
    m < (24*r*r*(r+1)+1)*(A.filter (fun a => r*a < (r+1)*m)).card →
    m < (3*r+4)*(A.filter (fun a => 3 ∣ a)).card →
    m < (r+2)*(A.filter (fun a => 2 ∣ a)).card →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i
end OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1
end
-- STEP Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H1
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H1
-- END Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1

-- BEGIN Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2.R1
section

-- Reduction Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2.R1 of step Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2
-- Credit: @jenil-bodhani

namespace OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1

open Finset
open scoped Classical

/-- An explicit intermediate range contains a positive proportion of every large sparse ternary set. -/
def H1 : Prop :=
  ∃ V C : ℕ, 0 < V ∧ ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 (4*m) →
    (∀ a ∈ A, ∀ b : Fin 3 → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    m ≤ A.card → 2*(Ioc (3*m) (4*m) ∩ A).card ≤ m →
    m ≤ V*(A.filter (fun a => 4*m < 377916808*a ∧ (5*a ≤ 4*m ∨ (217*a < 200*m ∧ 5 ∣ a)))).card+C

/-- At every arity from four onward a positive proportion lies below the indicated support cutoff. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ V C : ℕ, 0 < V ∧ ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 ((r+1)*m) →
    (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    m ≤ A.card → 2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    m ≤ V*(A.filter (fun a => if 11 ≤ r then (r+2)*a ≤ (r+1)*m else ((4*r-1)*(r+1)+1)*a ≤ (4*r-1)*((r+1)*m))).card+C

/-- The remaining witness problem with a positive proportion of pivots in the necessary range. -/
def H3 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r < 2^(2^102 : ℕ) → ∀ V C : ℕ, 0 < V → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r+1)*m) → m+K < A.card →
    (∀ j < m, m-j < (A.filter fun a => (r+1)*j < a).card) →
    2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m →
    m < (24*r*r*(r+1)+1)*(A.filter (fun a => r*a < (r+1)*m)).card →
    m < (3*r+4)*(A.filter (fun a => 3 ∣ a)).card →
    m < (r+2)*(A.filter (fun a => 2 ∣ a)).card →
    m ≤ V*(A.filter (fun a => if r=3 then 4*m < 377916808*a ∧ (5*a ≤ 4*m ∨ (217*a < 200*m ∧ 5 ∣ a))
      else if 11 ≤ r then (r+2)*a ≤ (r+1)*m else ((4*r-1)*(r+1)+1)*a ≤ (4*r-1)*((r+1)*m))).card+C →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i
end OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1
end
-- STEP Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2.R1.H1
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2.R1.H1
-- STEP Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2.R1.H2
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2.R1.H2
-- END Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2.R1

-- BEGIN Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2.R1.H3.R1
section

-- Reduction Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2.R1.H3.R1 of the remaining sparse witness problem
-- Credit: @jenil-bodhani

namespace OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1_H3_R1

open Finset
open scoped Classical

/-- A positive proportion of the sparse set belongs to the exact residue class two modulo four. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ W D : ℕ, 0 < W ∧ ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r+1)*m) →
    (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    m ≤ A.card → 2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m →
    m ≤ W*(A.filter (fun a => a%4=2)).card+D

/-- The remaining witness problem when the exact dyadic valuation one occurs at positive density. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r < 2^(2^102 : ℕ) → ∀ V C W D : ℕ, 0 < V → 0 < W → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r+1)*m) → m+K < A.card →
    (∀ j < m, m-j < (A.filter fun a => (r+1)*j < a).card) →
    2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m →
    m < (24*r*r*(r+1)+1)*(A.filter (fun a => r*a < (r+1)*m)).card →
    m < (3*r+4)*(A.filter (fun a => 3 ∣ a)).card →
    m < (r+2)*(A.filter (fun a => 2 ∣ a)).card →
    m ≤ V*(A.filter (fun a => if r=3 then 4*m < 377916808*a ∧ (5*a ≤ 4*m ∨ (217*a < 200*m ∧ 5 ∣ a))
      else if 11 ≤ r then (r+2)*a ≤ (r+1)*m else ((4*r-1)*(r+1)+1)*a ≤ (4*r-1)*((r+1)*m))).card+C →
    m ≤ W*(A.filter (fun a => a%4=2)).card+D →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i
end OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1_H3_R1
end
-- STEP Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1
-- END Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2.R1.H3.R1

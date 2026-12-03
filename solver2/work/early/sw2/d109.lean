import Mathlib
import FormalConjectures.ErdosProblems.«441»
import FormalConjectures.ErdosProblems.«442»
import FormalConjectures.ErdosProblems.«445»
import FormalConjectures.ErdosProblems.«448»
import FormalConjectures.ErdosProblems.«456»
import FormalConjectures.ErdosProblems.«458»
import FormalConjectures.ErdosProblems.«461»
import FormalConjectures.ErdosProblems.«46»
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Chebyshev
set_option maxHeartbeats 40000

-- BEGIN Erdos441.erdos_441.variants.chen_dai_upper_bound.R1
section

/-!
The two-sided estimate of Chen and Dai splits into the lower bound from Erdős' construction and the one-sided
upper bound. For N at least 21 the comparison function sqrt(N / log N) * log log N is at least 1, so the constant
from the lower bound is absorbed.
-/

namespace OMA.R_Erdos441_erdos_441_variants_chen_dai_upper_bound_R1

open Filter Asymptotics

/-- The lower bound from Erdős' construction. -/
def H1 : Prop := ∃ C : ℝ, ∀ N : ℕ, √(9 / 8 * N) - C ≤ Erdos441.g N

/-- The one-sided upper bound of Chen and Dai. -/
def H2 : Prop := ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
  (Erdos441.g N : ℝ) ≤ √(9 / 8 * N) + C * (√(N / Real.log N) * Real.log (Real.log N))

lemma scale_ge_one (N : ℕ) (hN : 21 ≤ N) :
    1 ≤ √((N : ℝ) / Real.log N) * Real.log (Real.log N) := by
  have hNR : (21 : ℝ) ≤ N := by exact_mod_cast hN
  have he3 : Real.exp 3 ≤ 21 := by
    have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h2 : Real.exp 1 ≤ 2.7183 := by
      have := Real.exp_one_lt_d9
      linarith
    rw [h1]
    calc Real.exp 1 ^ 3 ≤ (2.7183 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h2 3
      _ ≤ 21 := by norm_num
  have hlog3 : 3 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos 3) (he3.trans hNR)
    rwa [Real.log_exp] at h
  have hloglog : 1 ≤ Real.log (Real.log N) := by
    have he : Real.exp 1 ≤ Real.log N := by
      have := Real.exp_one_lt_d9
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hlogle : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hsq : 1 ≤ √((N : ℝ) / Real.log N) := by
    rw [Real.one_le_sqrt, le_div_iff₀ (by linarith)]
    linarith
  calc (1 : ℝ) = 1 * 1 := by norm_num
    _ ≤ _ := mul_le_mul hsq hloglog (by norm_num) (by positivity)
end OMA.R_Erdos441_erdos_441_variants_chen_dai_upper_bound_R1
end
-- STEP Erdos441.erdos_441.variants.chen_dai_upper_bound.R1.H1
example : OMA.R_Erdos441_erdos_441_variants_chen_dai_upper_bound_R1.H1 := by
  unfold OMA.R_Erdos441_erdos_441_variants_chen_dai_upper_bound_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos441.erdos_441.variants.chen_dai_upper_bound.R1.H1
-- STEP Erdos441.erdos_441.variants.chen_dai_upper_bound.R1.H2
example : OMA.R_Erdos441_erdos_441_variants_chen_dai_upper_bound_R1.H2 := by
  unfold OMA.R_Erdos441_erdos_441_variants_chen_dai_upper_bound_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos441.erdos_441.variants.chen_dai_upper_bound.R1.H2
-- END Erdos441.erdos_441.variants.chen_dai_upper_bound.R1

-- BEGIN Erdos442.erdos_442.variants.tao.R1
section

/-! Separate the logarithmic growth of Tao's explicit set from its weighted
divisor estimate, using the construction for parameter one in
https://arxiv.org/abs/2407.04226v1. -/

-- Reduction Erdos442.erdos_442.variants.tao.R1 of Erdős Problem 442 — tao
-- Credit: @dk8827
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_Erdos442_erdos_442_variants_tao_R1

open Filter Asymptotics
open scoped BigOperators

/-- The logarithmic mass asymptotic for the squarefree numbers in Tao's construction. -/
def H1 : Prop :=
  ∀ (t : ℕ → ℝ) (A : Set ℕ),
    (∀ k, t k = Real.exp (Real.exp ((k : ℝ) ^ 2))) →
    (∀ n, n ∈ A ↔ Squarefree n ∧ ∃ k : ℕ, 1 ≤ k ∧
      t k < (n : ℝ) ∧ (n : ℝ) ≤ t (k + 1) ∧
      (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t k)).card ≤ k ∧
      (n.primeFactors.filter (fun p : ℕ => t k < (p : ℝ))).card ≤ 1) →
    ∃ f : ℝ → ℝ, f =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ᶠ x : ℝ in atTop,
        let L := Erdos442.Real.maxLogOne
        ∑ n ∈ (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ), (1 : ℝ) / n =
          Real.exp ((1 / 2 + f x) * √(L (L x)) * L (L (L x)))

/-- The separate divisor-mass estimate for the same explicit set.
The divisor weight can be its value rather than Euler's totient. -/
def H2 : Prop :=
  ∀ (t : ℕ → ℝ) (A : Set ℕ),
    (∀ k, t k = Real.exp (Real.exp ((k : ℝ) ^ 2))) →
    (∀ n, n ∈ A ↔ Squarefree n ∧ ∃ k : ℕ, 1 ≤ k ∧
      t k < (n : ℝ) ∧ (n : ℝ) ≤ t (k + 1) ∧
      (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t k)).card ≤ k ∧
      (n.primeFactors.filter (fun p : ℕ => t k < (p : ℝ))).card ≤ 1) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      let S := (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ).toFinset
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (d : ℝ) * (∑ n ∈ S.filter (fun n => d ∣ n), (1 : ℝ) / n) ^ 2 ≤
        C * (∑ n ∈ S, (1 : ℝ) / n) ^ 2

lemma finite_lcm_le_divisor {N : ℕ} (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) :
    ∑ nm ∈ S ×ˢ S, (1 : ℝ) / nm.1.lcm nm.2 ≤
      ∑ d ∈ Finset.Icc 1 N, (d : ℝ) * (∑ n ∈ S.filter (fun n => d ∣ n), (1 : ℝ) / n) ^ 2 := by
  classical
  let D := Finset.Icc 1 N
  let w (d n : ℕ) : ℝ := if d ∣ n then (1 : ℝ) / n else 0
  have hw (d n : ℕ) : 0 ≤ w d n := by
    dsimp [w]
    split <;> positivity
  rw [Finset.sum_product]
  calc
    _ ≤ ∑ n ∈ S, ∑ m ∈ S, ∑ d ∈ D, (d : ℝ) * w d n * w d m := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro m hm
      have hnpos : 0 < n := (Finset.mem_Icc.mp (hS hn)).1
      have hmpos : 0 < m := (Finset.mem_Icc.mp (hS hm)).1
      have hg : n.gcd m ∈ D := Finset.mem_Icc.mpr
        ⟨Nat.gcd_pos_of_pos_left m hnpos, (Nat.gcd_le_left m hnpos).trans (Finset.mem_Icc.mp (hS hn)).2⟩
      have hmul : (n.gcd m : ℝ) * (n.lcm m : ℝ) = n * m := by exact_mod_cast Nat.gcd_mul_lcm n m
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hl0 : (n.lcm m : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hnpos hmpos).ne'
      calc
        _ = (n.gcd m : ℝ) * ((1 : ℝ) / n) * ((1 : ℝ) / m) := by
          field_simp
          nlinarith only [hmul]
        _ = (n.gcd m : ℝ) * w (n.gcd m) n * w (n.gcd m) m := by
          simp [w, Nat.gcd_dvd_left, Nat.gcd_dvd_right]
        _ ≤ _ := Finset.single_le_sum (f := fun d : ℕ => (d : ℝ) * w d n * w d m)
          (fun d _ => mul_nonneg (mul_nonneg (by positivity) (hw d n)) (hw d m)) hg
    _ = ∑ n ∈ S, ∑ d ∈ D, ∑ m ∈ S, (d : ℝ) * w d n * w d m :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ d ∈ D, ∑ n ∈ S, ∑ m ∈ S, (d : ℝ) * w d n * w d m := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hsum : (∑ n ∈ S.filter (fun n => d ∣ n), (1 : ℝ) / n) = ∑ n ∈ S, w d n := by
        rw [Finset.sum_filter]
      rw [hsum]
      calc
        _ = ∑ n ∈ S, ((d : ℝ) * w d n) * (∑ m ∈ S, w d m) :=
          Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
        _ = (∑ n ∈ S, (d : ℝ) * w d n) * (∑ m ∈ S, w d m) := (Finset.sum_mul _ _ _).symm
        _ = _ := by rw [← Finset.mul_sum, mul_assoc, pow_two]
end OMA.R_Erdos442_erdos_442_variants_tao_R1
end
-- STEP Erdos442.erdos_442.variants.tao.R1.H1
example : OMA.R_Erdos442_erdos_442_variants_tao_R1.H1 := by
  unfold OMA.R_Erdos442_erdos_442_variants_tao_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos442.erdos_442.variants.tao.R1.H1
-- STEP Erdos442.erdos_442.variants.tao.R1.H2
example : OMA.R_Erdos442_erdos_442_variants_tao_R1.H2 := by
  unfold OMA.R_Erdos442_erdos_442_variants_tao_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos442.erdos_442.variants.tao.R1.H2
-- END Erdos442.erdos_442.variants.tao.R1

-- BEGIN Erdos445.erdos_445.R1
section

-- Reduction Erdos445.erdos_445.R1 of Erdős Problem 445
-- Credit: @Oceanswave

/-!
# Modular-Periodicity & Pure-`ℕ` Power-Window Reduction of Erdős Problem 445

Reduces Erdős Problem 445
(`∀ c > 1 / 2, ∀ᶠ p in atTop, p.Prime → ∀ n : ℕ, Erdos445.Erdos445Prop c p n`) into two exact,
lossless components:
1. `H1`: **Periodicity Reduction (`n ↦ n % p`) & `rpow`-Free Window-Lifting Bridge** — reduces the
   unbounded shift `n : ℕ` modulo `p` to `r = n % p < p` (lifting witnesses `a', b'` by adding
   `p * (n / p)`, preserving modular inverses `a * b ≡ 1 [MOD p]` and gap lengths `a - n`), and
   lifts pure-`ℕ` power bounds `(a' - r) ^ (2 * k) < p ^ (k + 1)` into `(a : ℝ) < n + p ^ c` for
   arbitrary `c > 1 / 2`.
2. `H2`: **Pure-`ℕ` Bounded-Shift Modular-Inverse Window Core** — eliminates `c : ℝ`, `Real.rpow`,
   `ℝ`, `Erdos445Prop`, `Filter.atTop`, and shifts `n ≥ p` completely: for every `k ≥ 1`,
   eventually for every prime `p` and every `r < p`, there exist `a, b > r` with
   `(a - r) ^ (2 * k) < p ^ (k + 1)`, `(b - r) ^ (2 * k) < p ^ (k + 1)`, and `a * b ≡ 1 [MOD p]`.
-/

namespace OMA.R_Erdos445_erdos_445_R1

open Filter

/-- Periodicity reduction (`n ↦ n % p`) and `rpow`-free window-lifting bridge: pure-`ℕ` modular
inverse pairs in short windows starting at `r < p` imply `Erdos445.erdos_445`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → ∀ r : ℕ, r < p →
    ∃ a b : ℕ, r < a ∧ (a - r) ^ (2 * k) < p ^ (k + 1) ∧
      r < b ∧ (b - r) ^ (2 * k) < p ^ (k + 1) ∧ a * b ≡ 1 [MOD p]) →
  ∀ c : ℝ, c > 1 / 2 → ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n : ℕ, Erdos445.Erdos445Prop c p n

/-- Pure-`ℕ` bounded-shift modular-inverse window core: for every `k ≥ 1`, for all sufficiently
large primes `p` and every `r < p`, there exist `a, b > r` with `(a - r) ^ (2 * k) < p ^ (k + 1)`,
`(b - r) ^ (2 * k) < p ^ (k + 1)`, and `a * b ≡ 1 [MOD p]`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → ∀ r : ℕ, r < p →
    ∃ a b : ℕ, r < a ∧ (a - r) ^ (2 * k) < p ^ (k + 1) ∧
      r < b ∧ (b - r) ^ (2 * k) < p ^ (k + 1) ∧ a * b ≡ 1 [MOD p]
end OMA.R_Erdos445_erdos_445_R1
end
-- STEP Erdos445.erdos_445.R1.H1
example : OMA.R_Erdos445_erdos_445_R1.H1 := by
  unfold OMA.R_Erdos445_erdos_445_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos445.erdos_445.R1.H1
-- END Erdos445.erdos_445.R1

-- BEGIN Erdos448.erdos_448.variants.erdos_tenenbaum.R1
section

/-! # Lower and upper density estimates for the Erdős–Tenenbaum limit -/

-- Credit: @deepqntm

namespace OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1

open Erdos448 Filter Real Set Topology

/-- The lower power bound for the density of integers with unusually few occupied dyadic blocks. -/
def H1 : Prop :=
  ∀ p : ℝ, 1 < p → ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ε ^ p ≤ {n : ℕ | (tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}.upperDensity

/-- The upper power bound from Erdős and Tenenbaum's Theorem 1. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    {n : ℕ | (tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}.upperDensity ≤ C * ε ^ (1 - η)
end OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1
end
-- STEP Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H1
example : OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1.H1 := by
  unfold OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H1
-- STEP Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2
example : OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1.H2 := by
  unfold OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2
-- END Erdos448.erdos_448.variants.erdos_tenenbaum.R1

-- BEGIN Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1
section

-- Credit: @marcusbuffett

namespace OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1_H2_R1

open Set Filter Real Erdos448
open scoped Topology

/-- Small-ratio density estimate restricted to squarefree arguments. -/
def H1 : Prop := ∀ s : ℝ, 0 < s → s < 1 → ∃ C > 0, ∀ t : ℝ, 0 < t →
  {m : ℕ | Squarefree m ∧ (tauPlus m : ℝ) < t * m.divisors.card}.upperDensity ≤ C*t^s

/-- Squarefull dilation estimate. The weights after dilation are the divisor
counts of the squarefull numbers divided by those numbers. Their sum converges;
the tail of all positive multiples is bounded by the unweighted reciprocal tail. -/
def H2 : Prop := ∃ K : ℝ, 0 < K ∧ ∀ (c : ℝ), 0 ≤ c → ∀ B : ℕ → Set ℕ,
  (∀ d : ℕ, 0 < d → (∀ p : ℕ, p.Prime → p ∣ d → p^2 ∣ d) →
    (B d).upperDensity ≤ c * d.divisors.card) →
  {n : ℕ | ∃ d m : ℕ, 0 < d ∧ (∀ p : ℕ, p.Prime → p ∣ d → p^2 ∣ d) ∧
    n = d*m ∧ m ∈ B d}.upperDensity ≤ K*c

/-- Split off all prime powers of exponent at least two, without sharing a prime. -/
def H3 : Prop := ∀ n : ℕ, 0 < n →
  ∃ d m : ℕ, 0 < d ∧ n = d*m ∧ d.Coprime m ∧ Squarefree m ∧
    ∀ p : ℕ, p.Prime → p ∣ d → p^2 ∣ d

private theorem upperMono {S T : Set ℕ} (h : S ⊆ T) : S.upperDensity ≤ T.upperDensity := by
  apply Filter.limsup_le_limsup
  · apply Filter.Eventually.of_forall
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Set.ncard_le_ncard
      (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left Set.univ h))
      ((Set.finite_Iio n).subset Set.inter_subset_right)
  · exact isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun _ => by unfold Set.partialDensity; positivity)
  · exact isBoundedUnder_of_eventually_le (a := (1:ℝ))
      (Filter.Eventually.of_forall (fun _ => Set.partialDensity_le_one _ _ _))
end OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1_H2_R1
end
-- STEP Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1.H2
example : OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1.H2
-- STEP Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1.H3
example : OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1_H2_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1.H3
-- END Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1

-- BEGIN Erdos448.erdos_448.variants.ford.R1
section

/-! Complementary divisors reduce the dyadic block count to blocks below the
square-root scale, with absolute loss at most three. Double counting then
separates Ford's uniform divisor-in-an-interval estimate from the elementary
sum of its dyadic weights. -/
namespace OMA.R_Erdos448_erdos_448_variants_ford_R1

open Finset Filter Asymptotics Erdos448 Real
open scoped Topology

/-- Ford's dyadic divisor-interval bound, uniform up to the square-root scale.
The half-open block is exactly the integer interval (y,2y] for y=2^j-1/2. -/
def H1 : Prop :=
  let α : ℝ := 1 - (1 + log (log 2)) / log 2
  let w (j : ℕ) := ((j:ℝ)+1)^(-α) / (log ((j:ℝ)+2))^((3:ℝ)/2)
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ j ≤ Nat.log 2 x / 2,
    let D := (Icc 1 x).filter fun n => j ∈ n.divisors.image (Nat.log 2)
    c*((x:ℝ)*w j) ≤ D.card ∧ (D.card:ℝ) ≤ C*((x:ℝ)*w j)

/-- Summation of a power with a logarithmic factor, up to half the binary logarithm. -/
def H2 : Prop :=
  let α : ℝ := 1 - (1 + log (log 2)) / log 2
  let w (j : ℕ) := ((j:ℝ)+1)^(-α) / (log ((j:ℝ)+2))^((3:ℝ)/2)
  (fun x : ℕ => ∑ j ∈ range (Nat.log 2 x / 2 + 1), w j) =Θ[atTop]
    (fun x : ℕ => log (x:ℝ)^(1-α) / log (log (x:ℝ))^((3:ℝ)/2))

lemma log_product {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    Nat.log 2 d + Nat.log 2 e ≤ Nat.log 2 (d*e) ∧
      Nat.log 2 (d*e) ≤ Nat.log 2 d + Nat.log 2 e + 1 := by
  constructor
  · apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 hd) (Nat.pow_log_le_self 2 he)
  · have h := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d)
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) e)
    rw [← pow_add] at h
    have := Nat.log_lt_of_lt_pow (Nat.mul_ne_zero hd he) h
    omega

lemma block_card {x n : ℕ} (hn : n ≠ 0) (hnx : n ≤ x) :
    let S := n.divisors.image (Nat.log 2)
    let B := S.filter fun j => j ≤ Nat.log 2 x / 2
    B.card ≤ S.card ∧ S.card ≤ 3*B.card := by
  intro S B
  refine ⟨card_le_card (filter_subset _ _),?_⟩
  let L := Nat.log 2 n
  let Lx := Nat.log 2 x
  have cov : S ⊆ B ∪ B.image (fun k => L-k) ∪ B.image (fun k => L-(k+1)) := by
    intro j hj
    by_cases small : j ≤ Lx/2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj,small⟩))
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    obtain ⟨e,heq⟩ := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := by rintro rfl; simp_all
    have he0 : e ≠ 0 := by rintro rfl; simp_all
    have hlog := log_product hd0 he0
    rw [← heq] at hlog
    have hL : L ≤ Lx := Nat.log_mono_right hnx
    change _ ≤ L ∧ L ≤ _ at hlog
    have hediv : e ∈ n.divisors := Nat.mem_divisors.mpr ⟨⟨d,by simpa [Nat.mul_comm] using heq⟩,hn⟩
    have heb : Nat.log 2 e ∈ B := mem_filter.mpr ⟨mem_image.mpr ⟨e,hediv,rfl⟩,by change _ ≤ Lx/2; omega⟩
    by_cases h : Nat.log 2 d + Nat.log 2 e = L
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,heb,by omega⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨_,heb,by omega⟩)
  have h := card_le_card cov
  have h₁ := card_union_le B (B.image fun k => L-k)
  have h₂ := card_union_le (B ∪ B.image fun k => L-k) (B.image fun k => L-(k+1))
  have h₃ : (B.image fun k => L-k).card ≤ B.card := card_image_le
  have h₄ : (B.image fun k => L-(k+1)).card ≤ B.card := card_image_le
  omega

lemma total_blocks (x : ℕ) :
    let J := range (Nat.log 2 x / 2 + 1)
    let D (j : ℕ) := (Icc 1 x).filter fun n => j ∈ n.divisors.image (Nat.log 2)
    let U := ∑ j ∈ J, ((D j).card : ℝ)
    U ≤ ∑ n ∈ Icc 1 x, (tauPlus n : ℝ) ∧ (∑ n ∈ Icc 1 x, (tauPlus n : ℝ)) ≤ 3*U := by
  intro J D U
  let B (n : ℕ) := (n.divisors.image (Nat.log 2)).filter fun j => j ≤ Nat.log 2 x / 2
  have row (n : ℕ) : (B n).card = (J.filter fun j => j ∈ n.divisors.image (Nat.log 2)).card := by
    congr 1
    ext j
    simp [B,J,and_comm]
  have eqn : U = ∑ n ∈ Icc 1 x, ((B n).card : ℝ) := by
    dsimp only [U,D]
    simp_rw [row,card_filter]
    push_cast
    rw [sum_comm]
  have bounds (n : ℕ) (hn : n ∈ Icc 1 x) :
      ((B n).card:ℝ) ≤ tauPlus n ∧ (tauPlus n:ℝ) ≤ 3*(B n).card := by
    have hb := block_card (by have := (mem_Icc.mp hn).1; omega : n ≠ 0) (mem_Icc.mp hn).2
    constructor
    · exact_mod_cast hb.1
    · exact_mod_cast hb.2
  rw [eqn,mul_sum]
  exact ⟨sum_le_sum fun n hn => (bounds n hn).1,sum_le_sum fun n hn => (bounds n hn).2⟩
end OMA.R_Erdos448_erdos_448_variants_ford_R1
end
-- STEP Erdos448.erdos_448.variants.ford.R1.H1
example : OMA.R_Erdos448_erdos_448_variants_ford_R1.H1 := by
  unfold OMA.R_Erdos448_erdos_448_variants_ford_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos448.erdos_448.variants.ford.R1.H1
-- STEP Erdos448.erdos_448.variants.ford.R1.H2
example : OMA.R_Erdos448_erdos_448_variants_ford_R1.H2 := by
  unfold OMA.R_Erdos448_erdos_448_variants_ford_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos448.erdos_448.variants.ford.R1.H2
-- END Erdos448.erdos_448.variants.ford.R1

-- BEGIN Erdos456.erdos_456.parts.iii.R1
section

-- Reduction Erdos456.erdos_456.parts.iii.R1 of Erdős Problem 456 — iii
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Maximal-proper-divisor `sInf`-free reduction of Erdős Problem 456 (iii)

For every odd prime `q ≥ 3`:
1. `Erdos456.m (q - 1) = q` holds unconditionally, since `φ(q) = q - 1` while `0 < φ(k) < k ≤ q - 1`
   for all `2 ≤ k < q` and `φ(1) = 1 < q - 1`.
2. Any `n` with `m n = q` divides `φ(q) = q - 1`; if `n < q - 1`, then `n` divides `(q - 1) / r`
   for some prime `r ∣ (q - 1)`. Thus `∀ n, m n = q ↔ n = q - 1` is equivalent to every maximal
   proper divisor `(q - 1) / r` dividing `φ(k)` for some `0 < k < q`.

This eliminates `Erdos456.m`, `sInf`, `Set.Infinite`, and the universal quantifier over `n : ℕ`.
-/

namespace OMA.R_Erdos456_erdos_456_parts_iii_R1

/-- Bridge: `m (q - 1) = q` for odd primes and maximal proper divisor factorization reduce
`Erdos456.erdos_456.parts.iii` to checking `(q - 1) / r ∣ φ(k)` for prime divisors `r ∣ q - 1`. -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ q.Prime ∧ 3 ≤ q ∧
    ∀ r : ℕ, r.Prime → r ∣ (q - 1) → ∃ k : ℕ, 0 < k ∧ k < q ∧ ((q - 1) / r) ∣ Nat.totient k) →
  {q : ℕ | q.Prime ∧ ∀ n : ℕ, Erdos456.m n = q ↔ n = q - 1}.Infinite

/-- Open core: for every `N : ℕ`, there exists an odd prime `q ≥ N` (`3 ≤ q`) such that for every
prime `r ∣ (q - 1)`, there exists `0 < k < q` with `((q - 1) / r) ∣ Nat.totient k`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ q.Prime ∧ 3 ≤ q ∧
    ∀ r : ℕ, r.Prime → r ∣ (q - 1) → ∃ k : ℕ, 0 < k ∧ k < q ∧ ((q - 1) / r) ∣ Nat.totient k
end OMA.R_Erdos456_erdos_456_parts_iii_R1
end
-- STEP Erdos456.erdos_456.parts.iii.R1.H1
example : OMA.R_Erdos456_erdos_456_parts_iii_R1.H1 := by
  unfold OMA.R_Erdos456_erdos_456_parts_iii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos456.erdos_456.parts.iii.R1.H1
-- END Erdos456.erdos_456.parts.iii.R1

-- BEGIN Erdos456.erdos_456.variants.linniks_theorem.R1
section

/-! The polynomial bound for the least prime p_n that is 1 mod n, from Linnik's theorem on the
least prime in an arithmetic progression (Linnik, On the least prime in an arithmetic
progression, Mat. Sbornik 15 (1944)). Linnik's theorem is stated here for the residue class 1
in the same form as the hypothesis H2 of the merged reduction
Erdos694.erdos_694.R1, so one proof serves both. The remaining step is the passage from the
existence of a small prime to a bound for the infimum p_n. -/

namespace OMA.R_Erdos456_erdos_456_variants_linniks_theorem_R1
open Filter Asymptotics

/-- Linnik's theorem for the residue class 1. -/
def H1 : Prop := ∃ C : ℝ, ∃ L : ℕ, 1 ≤ C ∧ 1 ≤ L ∧
  ∀ M : ℕ, 1 ≤ M → ∃ ℓ : ℕ, Nat.Prime ℓ ∧ M ∣ ℓ - 1 ∧ (ℓ : ℝ) ≤ C * (M : ℝ) ^ L

/-- A prime that is 1 mod n and at most C n^L for every n bounds the least such prime. -/
def H2 : Prop := ∀ (C : ℝ) (L : ℕ),
  (∀ M : ℕ, 1 ≤ M → ∃ ℓ : ℕ, Nat.Prime ℓ ∧ M ∣ ℓ - 1 ∧ (ℓ : ℝ) ≤ C * (M : ℝ) ^ L) →
  (fun n : ℕ ↦ (Erdos456.p n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (L : ℝ))
end OMA.R_Erdos456_erdos_456_variants_linniks_theorem_R1
end
-- STEP Erdos456.erdos_456.variants.linniks_theorem.R1.H2
example : OMA.R_Erdos456_erdos_456_variants_linniks_theorem_R1.H2 := by
  unfold OMA.R_Erdos456_erdos_456_variants_linniks_theorem_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos456.erdos_456.variants.linniks_theorem.R1.H2
-- END Erdos456.erdos_456.variants.linniks_theorem.R1

-- BEGIN Erdos458.erdos_458.R1
section

/-!
The quotient of the two least common multiples counts one base prime
for every prime power in the gap. In logarithms this is a von Mangoldt sum.
For lower endpoints at least 32, a gap whose support fits inside one
square-or-higher power and one cube-or-higher power below twice the
endpoint satisfies the bound automatically.
-/

namespace OMA.R_Erdos458_erdos_458_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ b →
    Real.log (Erdos458.lcm_upto b : ℝ) - Real.log (Erdos458.lcm_upto a : ℝ) =
      ∑ n ∈ Ioc a b, vonMangoldt n

def H2 : Prop :=
  ∀ k : ℕ,
    let a := k.nth (_root_.Prime : ℕ → Prop)
    let b := (k + 1).nth (_root_.Prime : ℕ → Prop) - 1
    (¬ (32 ≤ a ∧ ∃ r s u v : ℕ, r.Prime ∧ s.Prime ∧ 2 ≤ u ∧ 3 ≤ v ∧
      r ^ u < 2 * a ∧ s ^ v < 2 * a ∧
      ∀ n ∈ Ioc a b, IsPrimePow n → n = r ^ u ∨ n = s ^ v)) →
    (∑ n ∈ Ioc a b, vonMangoldt n) < Real.log (a : ℝ)

section Proof


private theorem two_powers_product_lt (a r s u v : ℕ)
    (ha : 32 ≤ a) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hu : 2 ≤ u) (hv : 3 ≤ v) (hru : r ^ u < 2 * a) (hsv : s ^ v < 2 * a) :
    r * s < a := by
  have hr2 : r ^ 2 < 2 * a := (Nat.pow_le_pow_right hr hu).trans_lt hru
  have hs3 : s ^ 3 < 2 * a := (Nat.pow_le_pow_right hs hv).trans_lt hsv
  have hr6 : r ^ 6 < (2 * a) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul]
    exact Nat.pow_lt_pow_left hr2 (by decide)
  have hs6 : s ^ 6 < (2 * a) ^ 2 := by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul]
    exact Nat.pow_lt_pow_left hs3 (by decide)
  have hmul := Nat.mul_lt_mul_of_lt_of_lt hr6 hs6
  have htop : (2 * a) ^ 3 * (2 * a) ^ 2 ≤ a ^ 6 := by
    have h := Nat.mul_le_mul_right (a ^ 5) ha
    convert h using 1 <;> ring
  have hpow : (r * s) ^ 6 < a ^ 6 := by
    rw [mul_pow]
    exact hmul.trans_le htop
  apply lt_of_not_ge
  intro h
  exact (not_lt_of_ge (Nat.pow_le_pow_left h 6)) hpow

private theorem sum_for_two_powers (a b r s u v : ℕ)
    (ha : 32 ≤ a) (hr : r.Prime) (hs : s.Prime)
    (hu : 2 ≤ u) (hv : 3 ≤ v) (hru : r ^ u < 2 * a) (hsv : s ^ v < 2 * a)
    (hsupport : ∀ n ∈ Ioc a b, IsPrimePow n → n = r ^ u ∨ n = s ^ v) :
    (∑ n ∈ Ioc a b, vonMangoldt n) < Real.log (a : ℝ) := by
  let S := (Ioc a b).filter (fun n => n = r ^ u ∨ n = s ^ v)
  have hsum : (∑ n ∈ S, vonMangoldt n) = ∑ n ∈ Ioc a b, vonMangoldt n := by
    apply sum_subset (filter_subset _ _)
    intro n hn hnS
    apply vonMangoldt_eq_zero_iff.mpr
    exact fun hp => hnS (mem_filter.mpr ⟨hn, hsupport n hn hp⟩)
  have hsub : S ⊆ ({r ^ u, s ^ v} : Finset ℕ) := by
    intro n hn
    simpa only [mem_insert, mem_singleton] using (mem_filter.mp hn).2
  have hPairBound : (∑ n ∈ ({r ^ u, s ^ v} : Finset ℕ), vonMangoldt n) ≤
      Real.log r + Real.log s := by
    have hrlog : 0 ≤ Real.log (r : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hr.one_lt.le)
    have hevalR : vonMangoldt (r ^ u) = Real.log r := by
      rw [vonMangoldt_apply_pow (by omega : u ≠ 0), vonMangoldt_apply_prime hr]
    have hevalS : vonMangoldt (s ^ v) = Real.log s := by
      rw [vonMangoldt_apply_pow (by omega : v ≠ 0), vonMangoldt_apply_prime hs]
    by_cases heq : r ^ u = s ^ v
    · have hset : ({r ^ u, s ^ v} : Finset ℕ) = {s ^ v} := by simp [heq]
      rw [hset, sum_singleton, hevalS]
      linarith
    · rw [sum_pair heq, hevalR, hevalS]
  have hprod := two_powers_product_lt a r s u v ha hr.one_lt.le hs.one_lt.le hu hv hru hsv
  have hlog : Real.log (r : ℝ) + Real.log (s : ℝ) < Real.log (a : ℝ) := by
    rw [← Real.log_mul (by exact_mod_cast hr.ne_zero) (by exact_mod_cast hs.ne_zero)]
    exact Real.log_lt_log (by exact_mod_cast Nat.mul_pos hr.pos hs.pos) (by exact_mod_cast hprod)
  rw [← hsum]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans_lt
    (hPairBound.trans_lt hlog)
end Proof
end OMA.R_Erdos458_erdos_458_R1
end
-- STEP Erdos458.erdos_458.R1.H1
example : OMA.R_Erdos458_erdos_458_R1.H1 := by
  unfold OMA.R_Erdos458_erdos_458_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos458.erdos_458.R1.H1
-- END Erdos458.erdos_458.R1

-- BEGIN Erdos46.erdos_46.variants.infinitely_many_disjoint.R1
section

/-!
# Disjoint monochromatic unit fractions

Ernest S. Croot III, On a coloring conjecture about unit fractions, Annals of
Mathematics 157 (2003), 545–556, equation (1.1) and the Main Theorem.
https://annals.math.princeton.edu/wp-content/uploads/annals-v157-n2-p04.pdf

The two inputs ask for large reciprocal mass in a short interval of smooth
integers and for unit-sum extraction from a heavy subset. Both use the same
explicit sublinear error around the normal orders of the two prime-factor counts.
-/

namespace OMA.R_Erdos46_erdos_46_variants_infinitely_many_disjoint_R1

/-- Arbitrarily far out there are regular pools with reciprocal mass above any prescribed bound. -/
def H1 : Prop :=
  let regular (θ δ : ℝ) (N n : ℕ) :=
    N ≤ n ∧ (n : ℝ) ≤ (N : ℝ) ^ (1 + δ) ∧
    (∀ q ∈ n.divisors, IsPrimePow q → (q : ℝ) ≤ (N : ℝ) ^ θ) ∧
    |(n.primeFactors.card : ℝ) - Real.log (Real.log n)| ≤
      (Real.log (Real.log n)) ^ (3 / 4 : ℝ) ∧
    |(n.primeFactorsList.length : ℝ) - Real.log (Real.log n)| ≤
      (Real.log (Real.log n)) ^ (3 / 4 : ℝ)
  ∃ θ δ : ℝ, 0 < θ ∧ 0 < δ ∧ θ + δ < 1 / 4 ∧
    ∀ r B : ℕ, ∃ N ≥ max 2 B, ∃ P : Finset ℕ,
      (∀ n ∈ P, regular θ δ N n) ∧ 6 * (r : ℚ) < ∑ n ∈ P, (1 / n : ℚ)

/-- Within a regular pool, any set of reciprocal mass greater than six contains a unit sum. -/
def H2 : Prop :=
  let regular (θ δ : ℝ) (N n : ℕ) :=
    N ≤ n ∧ (n : ℝ) ≤ (N : ℝ) ^ (1 + δ) ∧
    (∀ q ∈ n.divisors, IsPrimePow q → (q : ℝ) ≤ (N : ℝ) ^ θ) ∧
    |(n.primeFactors.card : ℝ) - Real.log (Real.log n)| ≤
      (Real.log (Real.log n)) ^ (3 / 4 : ℝ) ∧
    |(n.primeFactorsList.length : ℝ) - Real.log (Real.log n)| ≤
      (Real.log (Real.log n)) ^ (3 / 4 : ℝ)
  ∀ θ δ : ℝ, 0 < θ → 0 < δ → θ + δ < 1 / 4 → ∃ N₀ : ℕ,
    ∀ N ≥ N₀, ∀ C : Finset ℕ, (∀ n ∈ C, regular θ δ N n) →
      6 < (∑ n ∈ C, (1 / n : ℚ)) → ∃ S ⊆ C, (∑ n ∈ S, (1 / n : ℚ)) = 1

/-- Give each denominator at most `B` its own colour. A monochromatic sum of one
cannot use a singleton denominator of size at least two. -/
theorem one_beyond (one : type_of% @Erdos46.erdos_46) (c : ℕ → ℕ)
    (hc : (Set.range c).Finite) (B : ℕ) :
    ∃ S : Finset ℕ, (∀ n ∈ S, B < n) ∧ (∀ n ∈ S, 2 ≤ n) ∧
      ∑ n ∈ S, (1 / n : ℚ) = 1 ∧ (c '' (S : Set ℕ)).Subsingleton := by
  classical
  let f (n : ℕ) := if n ≤ B then n else B + 1 + c n
  have hf : (Set.range f).Finite := by
    apply ((Set.finite_Iic B).union (hc.image (fun j => B + 1 + j))).subset
    rintro _ ⟨n, rfl⟩
    by_cases h : n ≤ B
    · exact Or.inl (by simp [f, h])
    · exact Or.inr ⟨c n, ⟨n, rfl⟩, by simp [f, h]⟩
  obtain ⟨S, hden, hsum, hmono⟩ := one f hf
  have same {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) : f i = f j :=
    hmono ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
  have fresh (i : ℕ) (hi : i ∈ S) : B < i := by
    by_contra! hib
    have singleton : S = {i} := by
      apply Finset.Subset.antisymm
      · intro j hj
        have eq := same hi hj
        by_cases hjb : j ≤ B
        · simpa [f, hib, hjb] using eq.symm
        · simp only [f, if_pos hib, if_neg hjb] at eq
          omega
      · simpa only [Finset.singleton_subset_iff] using hi
    have heq : (1 : ℚ) / i = 1 := by simpa [singleton] using hsum
    have htwo : (2 : ℚ) ≤ i := by exact_mod_cast hden i hi
    have hpos : (0 : ℚ) < i := by linarith
    have := (div_eq_iff hpos.ne').mp heq
    linarith
  refine ⟨S, fresh, hden, hsum, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  have eq := same hi hj
  simpa [f, (fresh i hi).not_ge, (fresh j hj).not_ge] using eq

/-- Infinitely many pairwise disjoint monochromatic solutions follow from the
existence of one solution for every finite colouring. -/
theorem disjoint_of_one (one : type_of% @Erdos46.erdos_46) :
    type_of% @Erdos46.erdos_46.variants.infinitely_many_disjoint := by
  classical
  intro c hc
  choose S fresh hden hsum hmono using one_beyond one c hc
  let cutoff : ℕ → ℕ := Nat.rec 0 (fun _ b => max b ((S b).sup id))
  have step (i : ℕ) : cutoff (i + 1) = max (cutoff i) ((S (cutoff i)).sup id) := rfl
  have mono : Monotone cutoff := monotone_nat_of_le_succ fun i => by
    rw [step]; exact le_max_left _ _
  have sep {i j : ℕ} (hij : i < j) : Disjoint (S (cutoff i)) (S (cutoff j)) := by
    apply Finset.disjoint_left.mpr
    intro n hi hj
    have hn : n ≤ (S (cutoff i)).sup id := Finset.le_sup (f := id) hi
    have upto : (S (cutoff i)).sup id ≤ cutoff (i + 1) := by
      rw [step]; exact le_max_right _ _
    exact (fresh (cutoff j) n hj).not_ge (hn.trans (upto.trans (mono hij)))
  refine ⟨fun i => S (cutoff i), ?_, fun i => ⟨hden _, hsum _, hmono _⟩⟩
  intro i j hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact sep h
  · exact (sep h).symm

/-- Partition a finite pool by colour and sum its reciprocal weights by fibres. -/
lemma heavy_fibre (P K : Finset ℕ) (c : ℕ → ℕ)
    (maps : ∀ n ∈ P, c n ∈ K) (mass : 6 * (K.card : ℚ) < ∑ n ∈ P, (1 / n : ℚ)) :
    ∃ j ∈ K, 6 < ∑ n ∈ P.filter (fun n => c n = j), (1 / n : ℚ) := by
  by_contra! bound
  have total := Finset.sum_le_sum bound
  rw [Finset.sum_fiberwise_of_maps_to maps] at total
  simp only [Finset.sum_const, nsmul_eq_mul] at total
  linarith
end OMA.R_Erdos46_erdos_46_variants_infinitely_many_disjoint_R1
end
-- STEP Erdos46.erdos_46.variants.infinitely_many_disjoint.R1.H1
example : OMA.R_Erdos46_erdos_46_variants_infinitely_many_disjoint_R1.H1 := by
  unfold OMA.R_Erdos46_erdos_46_variants_infinitely_many_disjoint_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos46.erdos_46.variants.infinitely_many_disjoint.R1.H1
-- END Erdos46.erdos_46.variants.infinitely_many_disjoint.R1

-- BEGIN Erdos46.erdos_46.variants.positive_rat.R1
section

/-! Select one dense color after dilation by the denominator. Repeatedly apply the
unit-fraction theorem beyond the largest previous summand, then dilate the union. -/
namespace OMA.R_Erdos46_erdos_46_variants_positive_rat_R1
open Finset
open scoped Classical

/-- Some color class has positive upper density even after deleting any initial segment. -/
def H1 : Prop := ∀ c : ℕ → ℕ, (Set.range c).Finite → ∃ j : ℕ, ∀ B : ℕ,
  0 < {n : ℕ | B < n ∧ c n = j}.upperDensity

/-- Bloom's unit-sum theorem for sets of positive upper density. -/
def H2 : Prop := ∀ A : Set ℕ, 0 ∉ A → 0 < A.upperDensity →
  ∃ S : Finset ℕ, (S : Set ℕ) ⊆ A ∧ ∑ n ∈ S, (1 / n : ℚ) = 1
end OMA.R_Erdos46_erdos_46_variants_positive_rat_R1
end
-- STEP Erdos46.erdos_46.variants.positive_rat.R1.H1
example : OMA.R_Erdos46_erdos_46_variants_positive_rat_R1.H1 := by
  unfold OMA.R_Erdos46_erdos_46_variants_positive_rat_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos46.erdos_46.variants.positive_rat.R1.H1
-- STEP Erdos46.erdos_46.variants.positive_rat.R1.H2
example : OMA.R_Erdos46_erdos_46_variants_positive_rat_R1.H2 := by
  unfold OMA.R_Erdos46_erdos_46_variants_positive_rat_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos46.erdos_46.variants.positive_rat.R1.H2
-- END Erdos46.erdos_46.variants.positive_rat.R1

-- BEGIN Erdos461.erdos_461.R1
section

/-!
# Frontier-reducer split of Erdos461.erdos_461 (template b)

H1 is the bound f(n,t) ≥ c t for all large t, uniformly in n; H2 is f(n,t) ≥ 1 for t ≥ 1. Small t is absorbed by c' = min(c, 1/(T+1)). H2 is easy; nearly all difficulty stays in H1.
-/
namespace OMA.R_Erdos461_erdos_461_R1

open Filter Erdos461


def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, c * (t : ℝ) ≤ (f n t : ℝ)

def H2 : Prop :=
  ∀ n t : ℕ, 0 < t → 0 < f n t
end OMA.R_Erdos461_erdos_461_R1
end
-- STEP Erdos461.erdos_461.R1.H2
example : OMA.R_Erdos461_erdos_461_R1.H2 := by
  unfold OMA.R_Erdos461_erdos_461_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos461.erdos_461.R1.H2
-- END Erdos461.erdos_461.R1

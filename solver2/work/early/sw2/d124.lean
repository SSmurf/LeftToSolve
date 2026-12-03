import Mathlib
import FormalConjectures.ErdosProblems.«859»
import FormalConjectures.ErdosProblems.«872»
import FormalConjectures.ErdosProblems.«873»
import FormalConjectures.ErdosProblems.«876»
import FormalConjectures.ErdosProblems.«877»
import FormalConjectures.ErdosProblems.«878»
import FormalConjectures.ErdosProblems.«881»
import FormalConjectures.ErdosProblems.«885»
import FormalConjectures.ErdosProblems.«889»
import FormalConjectures.ErdosProblems.«89»
import Mathlib.Data.Nat.Periodic
set_option maxHeartbeats 40000

-- BEGIN Erdos859.erdos_859.variants.erdos_upper_lower_bounds.R1
section

/-! The natural density is exactly the fraction of one factorial period satisfying the
divisor sum condition. This leaves separate finite counting bounds. -/

-- Reduction Erdos859.erdos_859.variants.erdos_upper_lower_bounds.R1 of Erdős Problem 859 — erdos upper lower bounds
-- Credit: @dk8827
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos859_erdos_859_variants_erdos_upper_lower_bounds_R1

open Erdos859 Filter
open scoped Classical Topology

-- One period is the interval of positive integers from 1 through t!.
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ t : ℕ in atTop,
    1 / Real.log t ^ c <
      (Nat.count (fun n => n + 1 ∈ DivisorSumSet t) t.factorial : ℝ) / t.factorial

def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ t : ℕ in atTop,
    (Nat.count (fun n => n + 1 ∈ DivisorSumSet t) t.factorial : ℝ) / t.factorial <
      1 / Real.log t ^ c

lemma successor_mem_periodic (t : ℕ) :
    Function.Periodic (fun n => n + 1 ∈ DivisorSumSet t) t.factorial := by
  intro n
  apply propext
  change n + t.factorial + 1 ∈ DivisorSumSet t ↔ n + 1 ∈ DivisorSumSet t
  rw [show n + t.factorial + 1 = n + 1 + t.factorial by omega]
  have dvd_shift {s : Finset ℕ} (hs : t = ∑ i ∈ s, i) {i : ℕ} (hi : i ∈ s)
      (hipos : 0 < i) : i ∣ n + 1 + t.factorial ↔ i ∣ n + 1 := by
    have hle : i ≤ t := hs ▸ Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hi
    exact (Nat.dvd_add_iff_left (Nat.dvd_factorial hipos hle)).symm
  constructor
  · rintro ⟨s, hs, hsum⟩
    refine ⟨s, fun i hi => ?_, hsum⟩
    have hdiv := (Nat.mem_divisors.mp (hs hi)).1
    have hipos := Nat.pos_of_dvd_of_pos hdiv (by omega)
    exact Nat.mem_divisors.mpr ⟨(dvd_shift hsum hi hipos).mp hdiv, by omega⟩
  · rintro ⟨s, hs, hsum⟩
    refine ⟨s, fun i hi => ?_, hsum⟩
    have hdiv := (Nat.mem_divisors.mp (hs hi)).1
    have hipos := Nat.pos_of_dvd_of_pos hdiv (by omega)
    exact Nat.mem_divisors.mpr ⟨(dvd_shift hsum hi hipos).mpr hdiv, by omega⟩

lemma periodic_count_ratio (p : ℕ → Prop) (d : ℕ)
    (hd : 0 < d) (hp : Function.Periodic p d) :
    Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop
      (𝓝 ((Nat.count p d : ℝ) / d)) := by
  let c : ℝ := Nat.count p d
  have hc : 0 ≤ c := by positivity
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hshift (k : ℕ) : Nat.count (fun i => p (i + d)) k = Nat.count p k := by
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    ext i
    simp only [Finset.mem_filter, hp i]
  have hblocks (q : ℕ) : Nat.count p (q * d) = q * Nat.count p d := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Nat.count_add', hshift, ih, Nat.succ_mul]
  have herror : ∀ᶠ n : ℕ in atTop,
      c / d - c / n ≤ (Nat.count p n : ℝ) / n ∧
      (Nat.count p n : ℝ) / n ≤ c / d + c / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let q := n / d
    have hsplit : q * d + n % d = n := by simpa [q, Nat.mul_comm] using Nat.div_add_mod n d
    have hrem := Nat.mod_lt n hd
    have hlo : q * d ≤ n := by omega
    have hhi : n ≤ (q + 1) * d := by rw [Nat.add_mul, one_mul]; omega
    have hloR : (q : ℝ) * d ≤ n := by exact_mod_cast hlo
    have hhiR : (n : ℝ) ≤ ((q : ℝ) + 1) * d := by exact_mod_cast hhi
    have hclo := (Nat.count_monotone p) hlo
    have hchi := (Nat.count_monotone p) hhi
    rw [hblocks] at hclo hchi
    have hcloR : (q : ℝ) * c ≤ Nat.count p n := by
      dsimp [c]
      exact_mod_cast hclo
    have hchiR : (Nat.count p n : ℝ) ≤ ((q : ℝ) + 1) * c := by
      dsimp [c]
      exact_mod_cast hchi
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hloRatio : (q : ℝ) ≤ (n : ℝ) / d := (le_div_iff₀ hdR).mpr hloR
    have hhiRatio : (n : ℝ) / d ≤ (q : ℝ) + 1 := (div_le_iff₀ hdR).mpr hhiR
    have hloScaled := mul_le_mul_of_nonneg_right hloRatio hc
    have hhiScaled := mul_le_mul_of_nonneg_right hhiRatio hc
    constructor
    · apply (le_div_iff₀ hnR).2
      calc
        (c / d - c / n) * n = (n / d) * c - c := by field_simp
        _ ≤ Nat.count p n := by linarith
    · apply (div_le_iff₀ hnR).2
      calc
        (Nat.count p n : ℝ) ≤ (n / d) * c + c := by linarith
        _ = (c / d + c / n) * n := by field_simp
  have hcOverN := tendsto_const_div_atTop_nhds_zero_nat c
  have hconst : Tendsto (fun _ : ℕ => c / d) atTop (𝓝 (c / d)) := tendsto_const_nhds
  have hlower := hconst.sub hcOverN
  have hupper := hconst.add hcOverN
  rw [sub_zero] at hlower
  rw [add_zero] at hupper
  exact hlower.squeeze' hupper (herror.mono fun _ hn => hn.1) (herror.mono fun _ hn => hn.2)

lemma divisor_sum_density (t : ℕ) :
    (DivisorSumSet t).HasDensity
      ((Nat.count (fun n => n + 1 ∈ DivisorSumSet t) t.factorial : ℝ) / t.factorial) := by
  let S := DivisorSumSet t
  let p (n : ℕ) := n ∈ S
  let c : ℝ := if p 0 then 1 else 0
  have hratio := periodic_count_ratio (fun n => p (n + 1)) t.factorial
    (Nat.factorial_pos _) (successor_mem_periodic t)
  have hsmall := (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
  have hscale : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) := by
    have hu := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hu
    rw [sub_zero] at hlim
    refine hlim.congr fun n => ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hl := (hratio.mul hscale).add hsmall
  simp only [mul_one, add_zero] at hl
  unfold Set.HasDensity
  apply (tendsto_add_atTop_iff_nat 1).1
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcount (k : ℕ) : (S ∩ Set.Iio k).ncard = Nat.count p k := by
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [p, and_comm]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  rw [hcount, Nat.count_succ']
  push_cast
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnext : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, c]
  split_ifs <;> field_simp
end OMA.R_Erdos859_erdos_859_variants_erdos_upper_lower_bounds_R1
end
-- STEP Erdos859.erdos_859.variants.erdos_upper_lower_bounds.R1.H1
example : OMA.R_Erdos859_erdos_859_variants_erdos_upper_lower_bounds_R1.H1 := by
  unfold OMA.R_Erdos859_erdos_859_variants_erdos_upper_lower_bounds_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos859.erdos_859.variants.erdos_upper_lower_bounds.R1.H1
-- STEP Erdos859.erdos_859.variants.erdos_upper_lower_bounds.R1.H2
example : OMA.R_Erdos859_erdos_859_variants_erdos_upper_lower_bounds_R1.H2 := by
  unfold OMA.R_Erdos859_erdos_859_variants_erdos_upper_lower_bounds_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos859.erdos_859.variants.erdos_upper_lower_bounds.R1.H2
-- END Erdos859.erdos_859.variants.erdos_upper_lower_bounds.R1

-- BEGIN Erdos872.erdos_872.parts.i.R1
section

-- Reduction Erdos872.erdos_872.parts.i.R1 of Erdős Problem 872 (Part i)
-- Credit: @Oceanswave

/-!
# Exact Minimax Strategy-Invariant Reduction of Erdős Problem 872 (Part i)

Reduces Erdős Problem 872(i) (`∃ ε > 0, ∀ᶠ n, (L n : ℝ) ≥ ε * n`, where `L n` is the fuel-indexed
minimax value of the primitive-set saturation game on `{2, ..., n}`) into two exact, lossless
components:
1. `H1`: **Minimax Strategy-Invariant Soundness & Pure-`ℕ` Linear Bridge** — proves by induction on
   `fuel` that any Prolonger strategy `σ : GamePos n → ℕ` coupled with a positional invariant
   `Inv : GamePos n → Prop` closed under Shortener responses certifies `T ≤ gameValueAux fuel true p`
   whenever `p.pool.card ≤ fuel`, and converts `n ≤ K * T` into `(L n : ℝ) ≥ (1 / K) * n`.
2. `H2`: **Pure-`ℕ` Prolonger Strategy-Invariant Core** — completely eliminates `gameValueAux`,
   `ℝ`, `ε`, and `Filter.atTop`: there exist `K ≥ 1` and `N` such that for all `n ≥ N`, there is a
   target `T` with `n ≤ K * T` and a Prolonger strategy-invariant pair `(Inv, σ)` on `GamePos n`.
-/

namespace OMA.R_Erdos872_erdos_872_parts_i_R1

open Filter
open scoped Classical

/-- Minimax strategy-invariant soundness and pure-`ℕ` linear bridge: existence of a linear-target
Prolonger strategy-invariant certificate implies `Erdos872.erdos_872.parts.i`. -/
def H1 : Prop :=
  (∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∃ T : ℕ, n ≤ K * T ∧
      ∃ (Inv : Erdos872.GamePos n → Prop) (σ : Erdos872.GamePos n → ℕ),
        Inv (Erdos872.startPos n) ∧
        ∀ p : Erdos872.GamePos n, Inv p →
          ((Erdos872.legalMoves p).Nonempty →
            σ p ∈ Erdos872.legalMoves p ∧
            let p₁ := Erdos872.applyMove p (σ p)
            ((Erdos872.legalMoves p₁).Nonempty →
              ∀ y ∈ Erdos872.legalMoves p₁, Inv (Erdos872.applyMove p₁ y)) ∧
            (¬ (Erdos872.legalMoves p₁).Nonempty → T ≤ p₁.claimed.card)) ∧
          (¬ (Erdos872.legalMoves p).Nonempty → T ≤ p.claimed.card)) →
  ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, (Erdos872.L n : ℝ) ≥ ε * n

/-- Pure-`ℕ` Prolonger strategy-invariant core: there exist `K ≥ 1` and `N` such that for every
`n ≥ N`, Prolonger has a positional invariant `Inv` and move function `σ` guaranteeing final
claimed cardinality at least `T` with `n ≤ K * T`. -/
def H2 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∃ T : ℕ, n ≤ K * T ∧
      ∃ (Inv : Erdos872.GamePos n → Prop) (σ : Erdos872.GamePos n → ℕ),
        Inv (Erdos872.startPos n) ∧
        ∀ p : Erdos872.GamePos n, Inv p →
          ((Erdos872.legalMoves p).Nonempty →
            σ p ∈ Erdos872.legalMoves p ∧
            let p₁ := Erdos872.applyMove p (σ p)
            ((Erdos872.legalMoves p₁).Nonempty →
              ∀ y ∈ Erdos872.legalMoves p₁, Inv (Erdos872.applyMove p₁ y)) ∧
            (¬ (Erdos872.legalMoves p₁).Nonempty → T ≤ p₁.claimed.card)) ∧
          (¬ (Erdos872.legalMoves p).Nonempty → T ≤ p.claimed.card)
end OMA.R_Erdos872_erdos_872_parts_i_R1
end
-- STEP Erdos872.erdos_872.parts.i.R1.H1
example : OMA.R_Erdos872_erdos_872_parts_i_R1.H1 := by
  unfold OMA.R_Erdos872_erdos_872_parts_i_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos872.erdos_872.parts.i.R1.H1
-- END Erdos872.erdos_872.parts.i.R1

-- BEGIN Erdos873.erdos_873.R1
section

-- Reduction Erdos873.erdos_873.R1 of Erdős Problem 873
-- Credit: @Oceanswave

/-!
# Finiteness, `k`-Antitonicity & Eventual Dyadic-Scale Reduction of Erdős Problem 873

Reduces Erdős Problem 873 (`∀ a ε > 0, 0 < a 0 → StrictMono a → ∃ k, ∀ X > 0, F a X k < (X^ε).toEReal`)
into two exact, lossless components:
1. `H1`: **Finiteness, `k`-Boosting & Dyadic-Scale Bridge** — eliminates `EReal`, `ℕ∞`, `Set.encard`,
   real `X`, small-`X` universal quantification (by boosting `k` to `max k (2 ^ M)`, forcing
   `lcm ≥ k ≥ X` and hence `F a X k = 0` for all `X ≤ 2 ^ M`), and real `ε` (via `1 / d`).
2. `H2`: **Eventual Dyadic `Finset`-Count Core** — for every strictly increasing `a : ℕ → ℕ` with
   `0 < a 0` and integer `d ≥ 1`, there exists `k` such that eventually in `m`,
   `# {i < 2 ^ m | lcm_{j < k} a (i + j) < 2 ^ m} < (2 ^ m) ^ (1 / d)`.
-/

namespace OMA.R_Erdos873_erdos_873_R1

open Filter
open scoped Classical

/-- Finiteness, `k`-boosting, and eventual dyadic-scale bridge: eventual `Finset`-count bounds on
powers of two `2 ^ m` at exponents `1 / d` imply the all-`X > 0` `EReal` statement
`Erdos873.erdos_873`. -/
def H1 : Prop :=
  (∀ (a : ℕ → ℕ) (d : ℕ), 0 < a 0 → StrictMono a → 1 ≤ d →
    ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
      (((Finset.range (2 ^ m)).filter (fun i =>
        (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m)).card : ℝ) <
          ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) →
  ∀ (a : ℕ → ℕ) (ε : ℝ), 0 < ε → 0 < a 0 → StrictMono a →
    ∃ k : ℕ, ∀ X : ℝ, 0 < X → Erdos873.F a X k < (X ^ ε).toEReal

/-- Eventual dyadic `Finset`-count core: for every strictly increasing positive sequence `a` and
every integer `d ≥ 1`, there exists `k` such that for all sufficiently large `m`, fewer than
`(2 ^ m) ^ (1 / d)` indices `i < 2 ^ m` satisfy `lcm(a_i, …, a_{i+k-1}) < 2 ^ m`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (d : ℕ), 0 < a 0 → StrictMono a → 1 ≤ d →
    ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
      (((Finset.range (2 ^ m)).filter (fun i =>
        (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m)).card : ℝ) <
          ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))
end OMA.R_Erdos873_erdos_873_R1
end
-- STEP Erdos873.erdos_873.R1.H1
example : OMA.R_Erdos873_erdos_873_R1.H1 := by
  unfold OMA.R_Erdos873_erdos_873_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos873.erdos_873.R1.H1
-- END Erdos873.erdos_873.R1

-- BEGIN Erdos876.erdos_876.variants.recip_sum_bounds.R1
section

-- Reduction Erdos876.erdos_876.variants.recip_sum_bounds.R1 of Erdős Problem 876 — recip sum bounds
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `2.064 < R < 4` for sum-free sets: the two bounds are independent

* `H1` is the upper bound of Levine and O'Sullivan: the reciprocal sum of every infinite sum-free
  set is at most some constant below `4`.
* `H2` is Abbott's lower bound: one infinite sum-free set with reciprocal sum above `2.064`.
  A witness: `{1, 2, 4, 8}`, then `25 + 24 i` for `i < 55`, then `36167 + 24 i` for `i < 46`,
  then `T, 2T, 4T, …` with `T = 1725553` (one more than the sum of the earlier elements). Its
  reciprocal sum is `2.06491…`.
* `main` only needs that `H1` bounds the set of sums, so that the supremum is a least upper bound.
-/

namespace OMA.R_Erdos876_erdos_876_variants_recip_sum_bounds_R1

open Erdos876

-- Levine–O'Sullivan (1977): a uniform bound below `4`.
def H1 : Prop := ∃ c : ℝ, c < 4 ∧ ∀ A : Set ℕ, A.Infinite → IsSubsetSumFree A →
    ∀ s : ℝ, HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s → s ≤ c

-- Abbott (1987): an infinite sum-free set with reciprocal sum above `2.064`.
def H2 : Prop := ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
    ∃ s : ℝ, 2.064 < s ∧ HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s
end OMA.R_Erdos876_erdos_876_variants_recip_sum_bounds_R1
end
-- STEP Erdos876.erdos_876.variants.recip_sum_bounds.R1.H1
example : OMA.R_Erdos876_erdos_876_variants_recip_sum_bounds_R1.H1 := by
  unfold OMA.R_Erdos876_erdos_876_variants_recip_sum_bounds_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos876.erdos_876.variants.recip_sum_bounds.R1.H1
-- STEP Erdos876.erdos_876.variants.recip_sum_bounds.R1.H2
example : OMA.R_Erdos876_erdos_876_variants_recip_sum_bounds_R1.H2 := by
  unfold OMA.R_Erdos876_erdos_876_variants_recip_sum_bounds_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos876.erdos_876.variants.recip_sum_bounds.R1.H2
-- END Erdos876.erdos_876.variants.recip_sum_bounds.R1

-- BEGIN Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.R1
section

/-!
Reduction R1 of `Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown`.

The exponent `1/4` in Balogh–Liu–Sharifzadeh–Treglown has two sides.
* H1, the lower bound: `2^(n/4) < f_m(n)` for all large `n`. This is the statement of
  `erdos_877.variants.cameron_erdos` (Cameron–Erdős): every subset of the odd numbers in the
  upper half extends to a distinct maximal sum-free set.
* H2, the upper bound: for every `ε > 0`, `f_m(n) ≤ 2^((1/4 + ε) n)` for all large `n`. This is the
  container-method part of [BLST15].

Together they give `log₂ f_m(n) / n → 1/4`: the ratio lies in `(1/4, 1/4 + ε]` for all large `n`.
-/

namespace OMA.R_Erdos877_erdos_877_variants_balogh_liu_sharifzadeh_treglown_R1

open Filter Real

/-- The Cameron–Erdős lower bound. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) / 4) < Erdos877.fm n

/-- The upper bound of Balogh, Liu, Sharifzadeh and Treglown. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε →
  ∀ᶠ n : ℕ in atTop, (Erdos877.fm n : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 + ε) * n)
end OMA.R_Erdos877_erdos_877_variants_balogh_liu_sharifzadeh_treglown_R1
end
-- STEP Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.R1.H1
example : OMA.R_Erdos877_erdos_877_variants_balogh_liu_sharifzadeh_treglown_R1.H1 := by
  unfold OMA.R_Erdos877_erdos_877_variants_balogh_liu_sharifzadeh_treglown_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.R1.H1
-- END Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.R1

-- BEGIN Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.R1.H2.R1
section

-- Reduction Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.R1.H2.R1 of step Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.R1.H2
-- Credit: @marcusbuffett

namespace OMA.R_Erdos877_erdos_877_variants_balogh_liu_sharifzadeh_treglown_R1_H2_R1

open Filter Finset
open scoped Classical

/-- The entropy bound for families supported on subsets of size at most n/64. -/
def H1 : Prop := ∀ (s : Finset ℕ) (F : Finset (Finset ℕ)),
  F ⊆ s.powerset → (∀ A ∈ F, 64 * A.card ≤ s.card) →
  (F.card : ℝ) ≤ (2 : ℝ) ^ ((s.card : ℝ) / 4)

/-- The BLST estimate restricted to maximal sum-free sets of positive density. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
  ((((Icc 1 n).powerset.filter (Erdos877.IsMaximalSumFree n)).filter
    (fun A => ¬ 64 * A.card ≤ n)).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 + δ) * n)
end OMA.R_Erdos877_erdos_877_variants_balogh_liu_sharifzadeh_treglown_R1_H2_R1
end
-- STEP Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.R1.H2.R1.H1
example : OMA.R_Erdos877_erdos_877_variants_balogh_liu_sharifzadeh_treglown_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos877_erdos_877_variants_balogh_liu_sharifzadeh_treglown_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.R1.H2.R1.H1
-- STEP Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.R1.H2.R1.H2
example : OMA.R_Erdos877_erdos_877_variants_balogh_liu_sharifzadeh_treglown_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos877_erdos_877_variants_balogh_liu_sharifzadeh_treglown_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.R1.H2.R1.H2
-- END Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.R1.H2.R1

-- BEGIN Erdos878.erdos_878.parts.vi.R1
section

-- Reduction Erdos878.erdos_878.parts.vi.R1 of Erdős Problem 878 (Part vi)
-- Credit: @Oceanswave

/-!
# Monotone Dyadic-Scale & Log-Layer Reduction of Erdős Problem 878 (Part vi)

Reduces Erdős Problem 878(vi) (`H(x) = O(x * log (log (log (log x))))`) into two exact, lossless
components:
1. `H1`: **Monotonicity & Dyadic Log-Layer Bridge** — proves `Erdos878.H` is monotone and nonneg,
   and bounds `H(x) ≤ H(2^(k+1))` on `[2^k, 2^(k+1))`, proving that a dyadic-scale triple-log bound
   `H(2^k) ≤ C * 2^k * log (log (log k))` implies `H =O[atTop] (fun x => x * log⁴ x)`.
2. `H2`: **Dyadic-Scale Triple-Log Core** — existence of `C > 0` such that eventually in `k`,
   `Erdos878.H (2 ^ k) ≤ C * (2 ^ k : ℝ) * Real.log (Real.log (Real.log (k : ℝ)))`.
-/

namespace OMA.R_Erdos878_erdos_878_parts_vi_R1

open Filter Asymptotics
open scoped Classical

/-- Monotonicity and dyadic log-layer bridge: an eventual dyadic bound
`H (2 ^ k) ≤ C * 2 ^ k * log (log (log k))` implies `Erdos878.erdos_878.parts.vi`. -/
def H1 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    Erdos878.H (2 ^ k) ≤ C * (2 ^ k : ℝ) * Real.log (Real.log (Real.log (k : ℝ)))) →
  Erdos878.H =O[atTop] (fun x : ℕ =>
    (x : ℝ) * Real.log (Real.log (Real.log (Real.log (x : ℝ)))))

/-- Dyadic-scale triple-log core: there exists `C > 0` such that for all sufficiently large `k`,
`Erdos878.H (2 ^ k) ≤ C * 2 ^ k * log (log (log k))`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    Erdos878.H (2 ^ k) ≤ C * (2 ^ k : ℝ) * Real.log (Real.log (Real.log (k : ℝ)))
end OMA.R_Erdos878_erdos_878_parts_vi_R1
end
-- STEP Erdos878.erdos_878.parts.vi.R1.H1
example : OMA.R_Erdos878_erdos_878_parts_vi_R1.H1 := by
  unfold OMA.R_Erdos878_erdos_878_parts_vi_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos878.erdos_878.parts.vi.R1.H1
-- END Erdos878.erdos_878.parts.vi.R1

-- BEGIN Erdos881.erdos_881.R1
section

/-! Reduction Erdos881.erdos_881.R1. Erdos asked whether every minimal asymptotic additive basis A
of order k (no infinite B inside A can be removed keeping a basis of order k) has an infinite
B inside A with A minus B an asymptotic basis of order k + 1. H1 is the case of order at most
one. No set of naturals is an asymptotic basis of order 0, and an asymptotic basis of order 1 is
a cofinite set A: removing B, the multiples of 3 above the threshold, leaves every large number
prime to 3, and every large n is a sum of two such numbers (residues 1 + 2, 2 + 2 and 1 + 1 for n
congruent to 0, 1 and 2 mod 3). H2 is the open rest: minimal bases of order at least 2. -/

namespace OMA.R_Erdos881_erdos_881_R1

/-- Minimal asymptotic bases of order at most one. -/
def H1 : Prop :=
  ∀ (k : ℕ) (A : Set ℕ), Erdos881.IsMinimalAsymptoticAddBasisOfOrder k A → k ≤ 1 →
    ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder (k + 1)

/-- The open core: minimal asymptotic bases of order at least two. -/
def H2 : Prop :=
  ∀ (k : ℕ) (A : Set ℕ), Erdos881.IsMinimalAsymptoticAddBasisOfOrder k A → 2 ≤ k →
    ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder (k + 1)
end OMA.R_Erdos881_erdos_881_R1
end
-- STEP Erdos881.erdos_881.R1.H1
example : OMA.R_Erdos881_erdos_881_R1.H1 := by
  unfold OMA.R_Erdos881_erdos_881_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos881.erdos_881.R1.H1
-- END Erdos881.erdos_881.R1

-- BEGIN Erdos885.erdos_885.R1
section

/-!
# Erdős problem 885: large intersections of factor-difference sets

For `k = 2, 3, 4` the pinned module proves explicit witnesses `k_eq_2`, `k_eq_3`, `k_eq_4`;
the `k = 1` case is immediate from `mem_factorDifferenceSet_of_eq` applied to `n = 2`.
The genuinely open content is `k ≥ 5`. This reduction splits the proved small cases from
that open core; `main` discharges `k = 1` inline and uses both hypotheses for `k ≥ 2`.
-/

-- Reduction Erdos885.erdos_885.R1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos885_erdos_885_R1

open Erdos885 Nat Set Finset

/-- Open core: the large-`k` case. -/
def H1 : Prop := ∀ k : ℕ, 5 ≤ k →
  ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = k ∧
    (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k

/-- Upstream-proved bridge: the explicit small witnesses for `k = 2, 3, 4`. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k → k ≤ 4 →
  ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = k ∧
    (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k
end OMA.R_Erdos885_erdos_885_R1
end
-- STEP Erdos885.erdos_885.R1.H2
example : OMA.R_Erdos885_erdos_885_R1.H2 := by
  unfold OMA.R_Erdos885_erdos_885_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos885.erdos_885.R1.H2
-- END Erdos885.erdos_885.R1

-- BEGIN Erdos889.erdos_889.variants.general.R1
section

/-!
# The general case of Erdős Problem 889 follows from the case l = 0

A prime factor of n + k is counted by v(n, k) exactly when it exceeds k. Hence v(n + l, k') and
v(n, l + k') count prime factors of the same integer n + l + k', and they differ only by primes in
the interval (k', l + k'], of which there are at most l. Taking suprema gives
v_0(n + l) ≤ v_l(n) + l, so v_0(n) → ∞ forces v_l(n) → ∞ for every fixed l.

H1 is Erdős Problem 889 itself (open). H2 is the elementary comparison.

Source: Erdős and Selfridge, Some problems on the prime factors of consecutive integers,
Illinois J. Math. 11 (1967), 428-430.
-/
-- Reduction Erdos889.erdos_889.variants.general.R1 of Erdős Problem 889
-- Credit: @LordMike

open Finset Nat Filter Topology

namespace OMA.R_Erdos889_erdos_889_variants_general_R1

/-- Erdős Problem 889, the case l = 0: v_0(n) tends to infinity. -/
def H1 : Prop := Tendsto Erdos889.v₀ atTop (𝓝 ⊤)

/-- Moving the start from n to n + l removes at most l counted primes. -/
def H2 : Prop := ∀ l n k : ℕ, Erdos889.v (n + l) k ≤ Erdos889.v n (l + k) + l

lemma v₀_le (h2 : H2) (l n : ℕ) : Erdos889.v₀ (n + l) ≤ Erdos889.v_l l n + l := by
  unfold Erdos889.v₀ Erdos889.v_l
  refine iSup_le fun k ↦ ?_
  have h : (Erdos889.v (n + l) k : ℕ∞) ≤ (Erdos889.v n (l + k) : ℕ∞) + l := by
    exact_mod_cast h2 l n k
  refine h.trans ?_
  gcongr
  exact le_iSup₂_of_le (l + k) (Nat.le_add_right l k) le_rfl
end OMA.R_Erdos889_erdos_889_variants_general_R1
end
-- STEP Erdos889.erdos_889.variants.general.R1.H2
example : OMA.R_Erdos889_erdos_889_variants_general_R1.H2 := by
  unfold OMA.R_Erdos889_erdos_889_variants_general_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos889.erdos_889.variants.general.R1.H2
-- END Erdos889.erdos_889.variants.general.R1

-- BEGIN Erdos889.erdos_889.variants.v1_eq_1_finite.R1
section

/-!
Erdős and Selfridge count a prime divisor of n+k exactly when it exceeds k.
If there are two counted primes, their product is at least (k+1)² and divides
n+k. Thus a finite window suffices to determine whether the supremum is one.
Separate the odd values, where the first shift forces n+1 to be a power of
two, from the remaining even values.

Source: Erdős and Selfridge, Some Problems on the Prime Factors of Consecutive
Integers, https://combinatorica.hu/~p_erdos/1967-21.pdf.
-/

open Finset Nat

namespace OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1

/-- The exact finite window for detecting whether v₁(n) equals one. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (Erdos889.v_l 1 n = 1 ↔
    ∀ k : ℕ, 1 ≤ k → k ^ 2 < n →
      ((n + k).primeFactors.filter (fun p ↦ k < p)).card ≤ 1)

/-- The odd case reduces to four small values. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n →
    (∀ k : ℕ, 1 ≤ k → k ^ 2 < n →
      ((n + k).primeFactors.filter (fun p ↦ k < p)).card ≤ 1) →
    n ∈ ({1, 3, 7, 15} : Set ℕ)

/-- The remaining finiteness problem for even starting points. -/
def H3 : Prop :=
  Set.Finite {n : ℕ | 0 < n ∧ Even n ∧
    ∀ k : ℕ, 1 ≤ k → k ^ 2 < n →
      ((n + k).primeFactors.filter (fun p ↦ k < p)).card ≤ 1}

section Proof
end Proof
end OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1
end
-- STEP Erdos889.erdos_889.variants.v1_eq_1_finite.R1.H1
example : OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1.H1 := by
  unfold OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos889.erdos_889.variants.v1_eq_1_finite.R1.H1
-- STEP Erdos889.erdos_889.variants.v1_eq_1_finite.R1.H2
example : OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1.H2 := by
  unfold OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos889.erdos_889.variants.v1_eq_1_finite.R1.H2
-- STEP Erdos889.erdos_889.variants.v1_eq_1_finite.R1.H3
example : OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1.H3 := by
  unfold OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos889.erdos_889.variants.v1_eq_1_finite.R1.H3
-- END Erdos889.erdos_889.variants.v1_eq_1_finite.R1

-- BEGIN Erdos89.erdos_89.R1
section

-- Redução do problema de Erdős nº 89.
-- Crédito pela submissão: @deyvidantonio

open Filter EuclideanGeometry

namespace OMA.R_Erdos89_erdos_89_R1

/-- Para cada número de pontos, há uma configuração que atinge o mínimo e cujas
coordenadas são inteiros algébricos reais. Parta de uma configuração que atinja
o mínimo e introduza duas variáveis por ponto. Exija que as distâncias ao
quadrado entre pontos distintos sejam positivas e que cada igualdade entre
distâncias ao quadrado da configuração original continue válida. Esse sistema
finito de condições polinomiais com coeficientes inteiros tem uma solução real.
Pelo princípio de transferência para corpos reais fechados, ele admite uma
solução em números algébricos reais. Ela preserva o número de pontos e tem no
máximo o número original de distâncias. Uma dilatação por um inteiro positivo
comum torna todas as coordenadas inteiras algébricas e preserva a contagem de
distâncias. A desigualdade inversa decorre da inclusão no plano real. -/
def H1 : Prop :=
  minimalDistinctDistances {p : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (p i)} =
    minimalDistinctDistances ℝ²

/-- Cota inferior para configurações cujas coordenadas são inteiros algébricos
reais. A constante deve ser uniforme sobre todos os corpos numéricos envolvidos.

Um caso particular é um conjunto A que ocupa uma fração fixa δ de uma grade
inteira de lado L. Tome um inteiro K > 4/δ e ponha M = ⌊L/K⌋. Para cada
distância d da grade de lado M, escolha um vetor v de comprimento d cujas
coordenadas estejam entre 0 e M-1. Os K+1 conjuntos A+jv, para 0 ≤ j ≤ K,
cabem numa grade de lado 2L. A soma das cardinalidades excede 4L², logo dois
deles se intersectam. Assim, kd ocorre como distância em A para algum inteiro
1 ≤ k ≤ K. Cada distância de A pode corresponder a no máximo K valores de d.
A contagem de distâncias da grade pelo teorema de Landau–Ramanujan dá a ordem
pretendida para A, com constante dependente de δ.

Outro caso admite uma cota linear. Seja Λ um reticulado plano de posto dois
cuja matriz de Gram não seja proporcional a uma matriz racional. Se algum
comprimento for realizado por vetores u e v com u ≠ ±v, então u+v e u−v
formam uma base ortogonal do espaço racional gerado por Λ. A razão dos seus
quadrados de comprimento é irracional, pois uma mudança racional de base
preserva a propriedade de a matriz de Gram ser proporcional a uma racional.
Escrevendo os vetores nessa base, a igualdade dos comprimentos força a igualdade
dos quadrados de ambas as coordenadas racionais. Há, portanto, no máximo quatro
vetores de cada comprimento. Se o par u,v não existir, há no máximo dois.
Em qualquer conjunto com n ≥ 2 pontos de uma translação de Λ, escolha o ponto
que minimiza um funcional linear com valores distintos nesses pontos. Os vetores
desse ponto para os demais estão num semiplano aberto. Ele contém no máximo
dois vetores de cada comprimento, pela simetria de sinal. Assim, pelo menos
⌈(n−1)/2⌉ distâncias distintas partem de um único ponto.

No conjunto todo, a cota melhora para n−1. No caso em que cada comprimento
só ocorre com os sinais opostos de um vetor, o ponto extremo já vê n−1.
No outro caso, use as coordenadas na base ortogonal acima. Para cada altura y,
seja X_y o conjunto das abscissas. Para cada diferença vertical absoluta d,
incluindo zero, seja F_d o conjunto das diferenças horizontais absolutas que
ocorrem com d. Ponha Y_k = {y : |X_y| ≥ k}. Cada diferença vertical d entre
duas alturas de Y_k satisfaz |F_d| ≥ k. De fato, as duas linhas têm pelo menos
k abscissas cada. Ordenando-as, obtemos pelo menos 2k−1 diferenças com sinal
e, portanto, pelo menos k valores absolutos. Se Y_k for não vazio, há ao menos
|Y_k| diferenças verticais absolutas, tomando como referência sua menor altura.
Somando em k, obtemos ∑_d |F_d| ≥ ∑_k |Y_k| = n. A razão irracional assegura
que cada par de diferenças absolutas determina um comprimento diferente.
Excluindo o zero, restam pelo menos n−1 distâncias. Uma progressão aritmética
colinear mostra que essa cota é ótima. -/
def H2 : Prop :=
  (fun n : ℕ => n / (n : ℝ).log.sqrt) =O[atTop]
    (fun n => (minimalDistinctDistances
      {p : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (p i)} n : ℝ))
end OMA.R_Erdos89_erdos_89_R1
end
-- STEP Erdos89.erdos_89.R1.H1
example : OMA.R_Erdos89_erdos_89_R1.H1 := by
  unfold OMA.R_Erdos89_erdos_89_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos89.erdos_89.R1.H1
-- END Erdos89.erdos_89.R1

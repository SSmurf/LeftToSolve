import Mathlib
import FormalConjectures.ErdosProblems.«142»
set_option maxHeartbeats 40000

-- ANC R Erdos142.erdos_142.variants.lower.R4
section

/-!
# A two-hypothesis reduction of the logarithmic little-o bound

One quantitative input for every progression length at least three (a power saving
over the logarithm) plus the elementary length-two estimate imply that r_k(N) is
little-o of N / log N for every k > 1. The reduction keeps the two inputs separate:
the first is the deep Szemeredi-type estimate, the second is a one-line combinatorial
fact about two-term progressions.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- A quantitative power saving beyond one logarithm for every length at least three. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

/-- A two-term-progression-free subset of an interval has at most one element. -/
def H2 : Prop :=
  ∀ N : ℕ, r 2 N ≤ 1

lemma power_saving_to_littleO (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)) :
    (fun N ↦ (r k N : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) / log (N : ℝ)) := by
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hSmall : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ (-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp hLog
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hbound, hLog.eventually (eventually_gt_atTop (0 : ℝ)),
    hSmall.eventually (gt_mem_nhds hc)] with N hN hLogN hfactor
  have hPos : 0 < log (N : ℝ) := hLogN
  have hNonneg : 0 ≤ (N : ℝ) / log (N : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hNonneg]
  calc
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε) := hN
    _ = log (N : ℝ) ^ (-ε) * ((N : ℝ) / log (N : ℝ)) := by
      rw [rpow_add hPos, rpow_one, rpow_neg hPos.le]
      field_simp
    _ ≤ c * ((N : ℝ) / log (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hfactor.le hNonneg

lemma constant_one_is_littleO :
    (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) / log (N : ℝ)) := by
  have hlim : Tendsto (fun N : ℕ ↦ log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hp : 0 < (N : ℝ) / log (N : ℝ) := div_pos (by positivity) (log_pos hN1)
    exact fun h => (hp.ne' h).elim
  · simpa only [one_div, inv_div] using hlim

lemma length_two_is_littleO (hTwo : H2) :
    (fun N ↦ (r 2 N : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) / log (N : ℝ)) := by
  apply IsBigO.trans_isLittleO _ constant_one_is_littleO
  apply IsBigO.of_bound 1
  exact Eventually.of_forall fun N => by
    simpa using (show (r 2 N : ℝ) ≤ 1 by exact_mod_cast hTwo N)
end OMA.R_Erdos142_erdos_142_variants_lower_R4
end

-- ANC R Erdos142.erdos_142.variants.lower.R4.H1.R7
section

/-!
# It suffices to save a power of the logarithm along an unbounded set of lengths

A set without `k`-term progressions has no `(k + 1)`-term progressions either, so
`r_k(N) ≤ r_(k+1)(N)` for `k ≥ 2` (`H1`; it fails for `k = 1`, where `r_1(N) = N` and
`r_2(N) = 1`). Hence an upper bound for one length is an upper bound for every shorter length,
and `R4.H1` (a saving of `(log N) ^ (1 + ε)` for every `k ≥ 3`) follows from the same saving for
arbitrarily long progressions only (`H2`). In particular the lengths `k = 3, 4, 5, …` need not be
treated one by one: any infinite family of lengths, such as `k = 2 ^ m + 1`, is enough.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7

open Erdos142 Filter Real

/-- Forbidding longer progressions allows larger sets. -/
def H1 : Prop :=
  ∀ k N : ℕ, 2 ≤ k → r k N ≤ r (k + 1) N

/-- The power saving beyond one logarithm for arbitrarily long progressions. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)
end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7
end

-- BEGIN Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1
section

/-!
# Absorb an implicit constant into the logarithmic saving

H1 absorbs any fixed real multiplicative constant by replacing the positive
extra logarithmic exponent epsilon with epsilon / 2. H2 asks only for a
bound with an implicit positive constant at arbitrarily large progression
lengths. Applying H1 to that bound gives the normalized parent statement.
-/

-- Credit: @weed1231
namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    C * (N : ℝ) / log (N : ℝ) ^ (1 + ε) ≤
      (N : ℝ) / log (N : ℝ) ^ (1 + ε / 2)

def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ C * (N : ℝ) / log (N : ℝ) ^ (1 + ε)
end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H1
-- END Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R1
section

/-!
H1 says that the extremal cardinality r k N is attained by a progression-free
subset of the finite interval. H2 states the remaining logarithmic density
bound directly for all such subsets, at arbitrarily large progression lengths.
Applying H2 to the maximizer supplied by H1 proves the parent bound. This
changes the interface of the open density estimate and does not prove it.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k N : ℕ, ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N

def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k →
      (S.card : ℝ) ≤ C * (N : ℝ) / log (N : ℝ) ^ (1 + ε)
end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R1.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R1.H1
-- END Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R3
section

/-!
# Quasipolynomial density reduction (`R3`) for `Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2`

Splits the interval polylogarithmic saving for `r k N` into:
1. `H1`: quasipolynomial decay `C * exp(-c * (log log N)^A)` (`A > 1`) is eventually `≤ 1 / (log N)^3`.
2. `H2`: for `N ≥ 3`, `x / N ≤ 1 / (log N)^3` implies `x ≤ N / (log N)^(1 + 1)`.
3. `H3`: open core asking for a Kelley–Meka-type quasipolynomial density bound on `r k N / N`
   for arbitrarily large `k`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ C c A : ℝ, 0 < C → 0 < c → 1 < A → ∀ᶠ N : ℕ in atTop,
    C * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) ≤ 1 / Real.log (N : ℝ) ^ (3 : ℝ)

def H2 : Prop :=
  ∀ (N : ℕ) (x : ℝ), 3 ≤ N → x / (N : ℝ) ≤ 1 / Real.log (N : ℝ) ^ (3 : ℝ) →
    x ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + (1 : ℝ))

def H3 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 1 < A ∧
    ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) / (N : ℝ) ≤ C * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)
end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3
end
-- STEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R3.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R3.H1
-- STEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R3.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R3.H2
-- END Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R3

-- BEGIN Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2
section

/-!
# From the prime-field bound to the interval bound beyond one logarithm (arbitrarily long progressions)

The target says that for every `K` there are `k ≥ K` and `ε > 0` with `r k N ≤ N / (log N) ^ (1 + ε)` for all large `N`. It follows from the same saving for `k`-AP-free subsets of
`ZMod p`, `p` prime, by the usual embedding:

1. `H1` (embedding): a `k`-AP-free subset of `[1, N]`, reduced modulo a prime `p > 2 N`, stays
   `k`-AP-free in `ZMod p`. Consecutive gaps of a progression modulo `p` through the image are
   congruent modulo `p` and differ by less than `p`, so they are equal integers. This is elementary.
2. `H2` (prime-field saving): for every `K` there are `k ≥ K` and `ε > 0` such that, for all large primes `p`, every `k`-AP-free `E ⊆ ZMod p` has `|E| ≤ p / (log p) ^ (1 + ε)`.

Given `N`, Bertrand's postulate gives a prime `p` with `2 N < p ≤ 4 N`. A maximal `k`-AP-free subset
of `[1, N]` embeds into `ZMod p` (`H1`), so `H2` bounds it by `p / (log p) ^ (1 + ε) ≤ 4 N / (log N) ^ (1 + ε)`.
Once `(log N) ^ (ε / 2) ≥ 4`, this is at most `N / (log N) ^ (1 + ε / 2)`.

The helper lemmas `apFree_iff` and `exists_maximizer` are copied from the merged reduction
`Erdos142.erdos_142.variants.lower.R3` (credit @mucoucah).
-/

-- Credit: @SulkBash

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2

open Erdos142 Filter

/-- Embedding: a `k`-AP-free subset of `[1, N]` stays `k`-AP-free modulo a prime `p > 2 N`. -/
def H1 : Prop :=
  ∀ k N p : ℕ, 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Saving beyond one logarithm for AP-free subsets of `ZMod p` (`p` a large prime). -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + ε)

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩
end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2
end
-- STEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H1
-- END Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2

-- BEGIN Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R1
section

/-!
H1 bounds a cyclic progression-free set by the integer extremal cardinality,
using the translated lift z.val+1 into the interval [1,m]. H2 retains the open
integer density bound at large primes for arbitrarily large progression lengths with exactly the parent's logarithmic
saving. Applying H1 gives the desired cyclic density estimate.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R1

open Erdos142 Filter

def H1 : Prop :=
  ∀ k m : ℕ, 2 ≤ k → 0 < m → ∀ E : Finset (ZMod m),
    (¬ ∃ a d : ZMod m, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod m) * d ∈ E) →
    E.card ≤ r k m

def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 2 ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ p : ℕ in atTop, p.Prime →
    (r k p : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + ε)
end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R1.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R1.H1
-- END Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R3
section

-- Reduction Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R3 of step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2
-- Credit: @Dolcruz

/-!
# Dyadic Geometric-Grid Reduction for Arbitrarily Long Progressions (`R4.H1.R7.H2.R3`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7.H2` from the continuous interval
scale `N` with denominator `(log N) ^ (1 + ε)` to the discrete dyadic scale `N = 2 ^ j` with
polynomial denominator `j ^ (1 + ε)`:

1. `H1` (Dyadic interpolation): for any `k : ℕ` and `ε > 0`, an eventual dyadic bound
   `r k (2 ^ j) ≤ 2 ^ j / j ^ (1 + ε)` implies the eventual full-interval bound
   `r k N ≤ N / (log N) ^ (1 + ε / 2)` (using monotonicity of `r k`, the dyadic sandwich
   `N < 2 ^ (Nat.log 2 N + 1) ≤ 2 N`, and absorbing `2 * (log 2) ^ (1 + ε)` into `(log N) ^ (ε / 2)`).
2. `H2` (Dyadic-scale saving for arbitrarily long progressions): for every `K`, there exist
   `k ≥ K` and `ε > 0` such that `r k (2 ^ j) ≤ 2 ^ j / j ^ (1 + ε)` eventually as `j → ∞`.

Conversely, any saving `r k N ≤ N / (log N) ^ (1 + ε)` restricts to `N = 2 ^ j` with
`log (2 ^ j) = j * log 2`, giving `r k (2 ^ j) ≤ 2 ^ j / j ^ (1 + ε / 2)` for large `j`, so
`H2` is logically equivalent to the parent step.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3

open Erdos142 Filter Real

/-- Eventual dyadic-scale polynomial saving in `j` implies eventual full-interval logarithmic saving
with exponent `1 + ε / 2`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    (∀ᶠ j : ℕ in atTop, (r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε)) →
    ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε / 2)

/-- Dyadic-scale power saving beyond one logarithm for arbitrarily long progressions. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j : ℕ in atTop,
    (r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε)
end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3
end
-- STEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R3.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R3.H1
-- END Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R3

-- ANC R Erdos142.erdos_142.variants.lower.R40
section

-- Reduction Erdos142.erdos_142.variants.lower.R3 of Erdős Problem 142 — lower
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40

open Asymptotics Erdos142 Filter
open scoped Topology

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma r_mono {k : ℕ} (hk : 1 < k) : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk M
  rw [hcard]
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hf

lemma r_add_le {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    r k (M + N) ≤ r k M + r k N := by
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk (M + N)
  let L := S.filter (· ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let U := (Finset.Icc 1 N).filter (fun x => M + x ∈ S)
  have hL : L.card ≤ r k M := by
    apply card_le_r
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · exact fun T hT hAP => hf T (hT.trans (Finset.filter_subset _ _)) hAP
  have hU : U.card ≤ r k N := by
    apply card_le_r (Finset.filter_subset _ _)
    rw [apFree_iff hk] at hf ⊢
    rintro ⟨a, d, hd, h⟩
    refine hf ⟨M + a, d, hd, fun i hi => ?_⟩
    change M + a + i * d ∈ S
    simpa only [add_assoc] using (Finset.mem_filter.mp (h i hi)).2
  have hR : R.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun x => x - M)
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      have hxN := (Finset.mem_Icc.mp (hS hxS)).2
      change x - M ∈ U
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by rwa [show M + (x - M) = x by omega]⟩
    · intro x hx y hy he
      have hxM := (Finset.mem_filter.mp hx).2
      have hyM := (Finset.mem_filter.mp hy).2
      change x - M = y - M at he
      omega
  calc
    r k (M + N) = L.card + R.card := hcard.trans
      (Finset.card_filter_add_card_filter_not (s := S) (· ≤ M)).symm
    _ ≤ r k M + r k N := Nat.add_le_add hL (hR.trans hU)

lemma r_mul_le {k : ℕ} (hk : 1 < k) (N q : ℕ) : r k (q * N) ≤ q * r k N := by
  induction q with
  | zero =>
    simp only [zero_mul]
    obtain ⟨S, hS, -, hcard⟩ := exists_maximizer hk 0
    rw [hcard]
    simpa using Finset.card_le_card hS
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (r_add_le hk (q * N) N).trans (Nat.add_le_add_right ih _)

lemma blockDensity_antitone {k : ℕ} (hk : 1 < k) : Antitone (fun j : ℕ => (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) := by
  intro i j hij
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hb : (r k (4 ^ (i + t)) : ℝ) ≤ (4 : ℝ) ^ t * r k (4 ^ i) := by
    exact_mod_cast (show r k (4 ^ (i + t)) ≤ 4 ^ t * r k (4 ^ i) by
      rw [pow_add, mul_comm]
      exact r_mul_le hk _ _)
  beta_reduce
  have hp : (0 : ℝ) < 4 ^ t := by positivity
  calc
    _ ≤ ((4 : ℝ) ^ t * r k (4 ^ i)) / 4 ^ (i + t) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = _ := by rw [pow_add]; field_simp

lemma littleO_of_blockDensity {k : ℕ} (hk : 1 < k)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, (j : ℝ) * ((r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) ≤ δ) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  rw [isLittleO_iff]
  intro ε hε
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let C := 8 * Real.log 4
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (h (ε / C) (div_pos hε hC))
  filter_upwards [eventually_ge_atTop (4 ^ max J 1)] with N hN
  let j := Nat.log 4 N
  have hj : max J 1 ≤ j := Nat.le_log_of_pow_le (by decide) hN
  have hj1 : 1 ≤ j := (le_max_right _ _).trans hj
  have hN4 : 4 ≤ N := by
    have hp : 4 ^ 1 ≤ (4 : ℕ) ^ max J 1 :=
      pow_le_pow_right₀ (by decide) (le_max_right _ _)
    simpa using hp.trans hN
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hfloor : 4 ^ j ≤ N := Nat.pow_log_le_self 4 (by omega)
  have hceil : N < 4 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hr : (r k N : ℝ) ≤ 4 * r k (4 ^ j) := by
    exact_mod_cast ((r_mono hk hceil.le).trans (by
      rw [pow_succ, mul_comm]
      exact r_mul_le hk _ _))
  have hlogN : Real.log (N : ℝ) ≤ 2 * (j : ℝ) * Real.log 4 := by
    have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hc : (N : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by exact_mod_cast hceil.le
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    calc
      _ ≤ Real.log ((4 : ℝ) ^ (j + 1)) := Real.log_le_log hpos hc
      _ ≤ _ := by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
        exact mul_le_mul_of_nonneg_right (by linarith) hlog.le
  have hd := hJ j ((le_max_left _ _).trans hj)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hd
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc, le_div_iff₀ hlN]
  calc
    _ ≤ (4 * (r k (4 ^ j) : ℝ)) * (2 * (j : ℝ) * Real.log 4) := by gcongr
    _ = C * ((j : ℝ) * r k (4 ^ j)) := by dsimp [C]; ring
    _ ≤ C * (ε / C * (4 : ℝ) ^ j) := mul_le_mul_of_nonneg_left hd hC.le
    _ = ε * (4 : ℝ) ^ j := by field_simp
    _ ≤ ε * N := mul_le_mul_of_nonneg_left (by exact_mod_cast hfloor) hε.le

lemma mem_shiftBlock_bounds {j x : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 (4 ^ j))
    (hx : x ∈ B.map (addLeftEmbedding (4 * 4 ^ j))) : 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j := by
  obtain ⟨b, hb, he⟩ := Finset.mem_map.mp hx
  change 4 * 4 ^ j + b = x at he
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (hB hb)
  omega

lemma pow_four_gap {i j : ℕ} (hij : i < j) : 4 * 4 ^ i ≤ 4 ^ j := by
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by decide) hij

lemma blockIndex_le {i j x y : ℕ} (hxy : x ≤ y) (hx : 4 * 4 ^ i < x)
    (hy : y ≤ 5 * 4 ^ j) : i ≤ j := by
  by_contra! h
  have hp := pow_four_gap h
  omega

lemma block_indices_of_midpoint {i j l x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hmid : x + z = 2 * y)
    (hx : 4 * 4 ^ i < x ∧ x ≤ 5 * 4 ^ i)
    (hy : 4 * 4 ^ j < y ∧ y ≤ 5 * 4 ^ j)
    (hz : 4 * 4 ^ l < z ∧ z ≤ 5 * 4 ^ l) : i = j ∧ j = l := by
  have hij := blockIndex_le hxy hx.1 hy.2
  have hjl := blockIndex_le hyz hy.1 hz.2
  have he : j = l := by
    by_contra hn
    have hp := pow_four_gap (lt_of_le_of_ne hjl hn)
    omega
  subst l
  refine ⟨?_, rfl⟩
  by_contra hn
  have hp := pow_four_gap (lt_of_le_of_ne hij hn)
  omega

lemma shifted_blocks_free {k : ℕ} (hk : 3 ≤ k) (I : Finset ℕ) (B : ℕ → Finset ℕ)
    (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j))
    (hf : ∀ j, (B j : Set ℕ).IsAPOfLengthFree k) :
    (I.biUnion (fun j => (B j).map (addLeftEmbedding (4 * 4 ^ j))) : Set ℕ).IsAPOfLengthFree k := by
  have hk' : 1 < k := by omega
  rw [apFree_iff hk']
  rintro ⟨a, d, hd, h⟩
  have hm (i : ℕ) (hi : i < k) : ∃ j, a + i * d ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j)) := by
    obtain ⟨j, -, hji⟩ := Finset.mem_biUnion.mp (h i hi)
    exact ⟨j, hji⟩
  choose! J hJ using hm
  have hb (i : ℕ) (hi : i < k) :=
    mem_shiftBlock_bounds (hB (J i)) (hJ i hi)
  have htrip (i : ℕ) (hi : i + 2 < k) : J i = J (i + 1) ∧ J (i + 1) = J (i + 2) := by
    apply block_indices_of_midpoint (x := a + i * d)
      (y := a + (i + 1) * d) (z := a + (i + 2) * d)
    · simp only [Nat.add_mul, one_mul]; omega
    · simp only [Nat.add_mul, one_mul, two_mul]; omega
    · simp only [Nat.add_mul, one_mul, two_mul]; omega
    · exact hb i (by omega)
    · exact hb (i + 1) (by omega)
    · exact hb (i + 2) hi
  have hsame (i : ℕ) (hi : i < k) : J i = J 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i < k := by omega
      apply Eq.trans _ (ih hi')
      by_cases ht : i + 2 < k
      · exact (htrip i ht).1.symm
      · have hprev := (htrip (i - 1) (by omega)).2.symm
        rwa [show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega] at hprev
  have ha : 4 * 4 ^ J 0 ≤ a := by simpa using (hb 0 (by omega)).1.le
  apply (apFree_iff hk').mp (hf (J 0))
  refine ⟨a - 4 * 4 ^ J 0, d, hd, fun i hi => ?_⟩
  have hm' := hJ i hi
  rw [hsame i hi] at hm'
  obtain ⟨b, hb', he⟩ := Finset.mem_map.mp hm'
  change 4 * 4 ^ J 0 + b = a + i * d at he
  rwa [show a - 4 * 4 ^ J 0 + i * d = b by omega]

lemma shiftBlocks_pairwiseDisjoint (I : Finset ℕ) (B : ℕ → Finset ℕ)
    (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j)) :
    Set.PairwiseDisjoint (I : Set ℕ) (fun j => (B j).map (addLeftEmbedding (4 * 4 ^ j))) := by
  intro i _ j _ hne
  apply Finset.disjoint_left.mpr
  intro x hxi hxj
  have hi := mem_shiftBlock_bounds (hB i) hxi
  have hj := mem_shiftBlock_bounds (hB j) hxj
  exact hne (le_antisymm (blockIndex_le le_rfl hi.1 hj.2)
    (blockIndex_le le_rfl hj.1 hi.2))

lemma shiftBlock_reciprocal_lower {j : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (4 ^ j)) :
    (B.card : ℝ) / (5 * 4 ^ j) ≤ ∑ x ∈ B.map (addLeftEmbedding (4 * 4 ^ j)), (x : ℝ)⁻¹ := by
  calc
    _ = ∑ _x ∈ B.map (addLeftEmbedding (4 * 4 ^ j)), (5 * (4 : ℝ) ^ j)⁻¹ := by
      simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      have hb := mem_shiftBlock_bounds hB hx
      apply inv_anti₀ (by exact_mod_cast (show 0 < x by omega))
      exact_mod_cast hb.2

lemma weighted_blockDensity_of_window {k : ℕ} (hk : 3 ≤ k)
    (hw : (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (∀ x ∈ S, ∃ j ∈ Finset.Ico n (2 * n), 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j) → (S : Set ℕ).IsAPOfLengthFree k → (∑ x ∈ S, (x : ℝ)⁻¹) ≤ ε)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, (j : ℝ) * ((r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) ≤ δ := by
  have hk' : 1 < k := by omega
  choose B hB hf hcard using fun t : ℕ => exists_maximizer hk' (4 ^ t)
  intro δ hδ
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hw (δ / 15) (by positivity))
  filter_upwards [eventually_ge_atTop (2 * max M 1)] with j hj
  let n := j / 2
  have hn : max M 1 ≤ n := by dsimp [n]; omega
  have hnj : 2 * n ≤ j := by dsimp [n]; omega
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hfactor : (j : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (show j ≤ 3 * n by dsimp [n] at *; omega)
  let I := Finset.Ico n (2 * n)
  let S := I.biUnion (fun t => (B t).map (addLeftEmbedding (4 * 4 ^ t)))
  have hS : ∀ x ∈ S, ∃ t ∈ I, 4 * 4 ^ t < x ∧ x ≤ 5 * 4 ^ t := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
    exact ⟨t, ht, mem_shiftBlock_bounds (hB t) hxt⟩
  have hmass := hM n ((le_max_left _ _).trans hn) S hS (shifted_blocks_free hk I B hB hf)
  have hcardI : I.card = n := by
    dsimp [I]
    rw [Nat.card_Ico]
    omega
  have hlower : (n : ℝ) * (((r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) / 5) ≤ ∑ x ∈ S, (x : ℝ)⁻¹ := by
    calc
      _ = ∑ _t ∈ I, ((r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) / 5 := by simp [hcardI]
      _ ≤ ∑ t ∈ I, ∑ x ∈ (B t).map (addLeftEmbedding (4 * 4 ^ t)), (x : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro t ht
        have htj : t ≤ j := ((Finset.mem_Ico.mp ht).2.le).trans hnj
        calc
          _ ≤ ((r k (4 ^ t) : ℝ) / (4 : ℝ) ^ t) / 5 :=
            div_le_div_of_nonneg_right (blockDensity_antitone hk' htj) (by norm_num)
          _ = (B t).card / (5 * (4 : ℝ) ^ t) := by
            simp only [hcard, div_div, mul_comm (5 : ℝ)]
          _ ≤ _ := shiftBlock_reciprocal_lower (hB t)
      _ = _ := (Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint I B hB)).symm
  have hc : 0 ≤ ((r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) := by positivity
  have hm := mul_le_mul_of_nonneg_right hfactor hc
  have hle := hlower.trans hmass
  linarith only [hm, hle]

lemma littleO_of_window {k : ℕ} (hk : 3 ≤ k) (hw : (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (∀ x ∈ S, ∃ j ∈ Finset.Ico n (2 * n), 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j) → (S : Set ℕ).IsAPOfLengthFree k → (∑ x ∈ S, (x : ℝ)⁻¹) ≤ ε)) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  exact littleO_of_blockDensity (by omega) (weighted_blockDensity_of_window hk hw)

lemma r_two_le_one (N : ℕ) : r 2 N ≤ 1 := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, Finset.card_empty⟩
    intro T hT hAP
    have he : T = ∅ := Set.eq_empty_of_subset_empty (by simpa using hT)
    subst T
    exact (Set.not_isAPOfLength_empty (by decide) hAP).elim
  · rintro m ⟨S, -, hfree, rfl⟩
    by_contra! hc
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hc
    have noPair {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) : False := by
      have hs : ({x, y} : Set ℕ) ⊆ (S : Set ℕ) :=
        Set.insert_subset_iff.mpr ⟨hx, Set.singleton_subset_iff.mpr hy⟩
      exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hfree _ hs (Nat.isAPOfLength_pair hxy))
    exact (lt_or_gt_of_ne hne).elim (noPair ha hb) (noPair hb ha)

lemma two_littleO :
    (fun N => (r 2 N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  have hlog :
      Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hc : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
      have hp : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact fun h => (div_pos (zero_lt_one.trans hp) (Real.log_pos hp)).ne' h |>.elim
    · simpa only [one_div, inv_div] using hlog
  apply IsBigO.trans_isLittleO _ hc
  apply IsBigO.of_bound 1
  exact Eventually.of_forall fun N => by simpa using (show (r 2 N : ℝ) ≤ 1 by
    exact_mod_cast r_two_le_one N)


/-- The three-term case of the lower bound (quantitative Roth). -/
def H1 : Prop :=
  (fun N => (r 3 N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log)

/-- The four-term case of the lower bound. -/
def H2 : Prop :=
  (fun N => (r 4 N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log)

/-- The five-term case of the lower bound. -/
def H3 : Prop :=
  (fun N => (r 5 N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log)

/-- One uniform little-o bound for every progression length at least six. -/
def H4 : Prop :=
  ∀ k : ℕ, 6 ≤ k → (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log)
end OMA.R_Erdos142_erdos_142_variants_lower_R40
end

-- BEGIN Erdos142.erdos_142.variants.lower.R40.H2.R1
section

/-!
A covering by translates allows each point to take the color of a translate
containing it. A monochromatic progression then translates back into the
original set. The coloring hypothesis follows by applying the fourth-power
logarithmic saving in section 9 of Quasipolynomial Bounds for Arithmetic
Progressions to the largest color class.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R40 (apFree_iff exists_maximizer littleO_of_blockDensity)

/-- A quantitative four-term van der Waerden bound on intervals of length 4^j. -/
def H1 : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ f : ℕ → Fin (4 * (j + 1) ^ 3),
    ∃ x d : ℕ, 0 < d ∧ ∀ i < 4,
      x + i * d ∈ Finset.Icc 1 (4 ^ j) ∧ f (x + i * d) = f x

/-- Translates of a set of density at least 1/q cover the interval.
There are 2N possible shifts at length N, of which exactly A.card cover
each point. With 4q(j+1) independent shifts at N = 4^j, the expected
number of uncovered points is less than one. -/
def H2 : Prop :=
  ∀ (j q : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 (4 ^ j) → 4 ^ j ≤ q * A.card →
    ∃ t : Fin (4 * q * (j + 1)) → ℕ, ∀ x ∈ Finset.Icc 1 (4 ^ j),
      ∃ c, ∃ a ∈ A, x + t c = a + 4 ^ j

lemma block_bound (hcolor : H1) (hcover : H2) :
    ∀ᶠ j : ℕ in atTop, (j + 1) ^ 2 * r 4 (4 ^ j) < 4 ^ j := by
  classical
  filter_upwards [hcolor] with j hj
  obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer (by decide : 1 < 4) (4 ^ j)
  rw [hcard]
  by_contra! hdense
  have h := hcover j ((j + 1) ^ 2) A hA hdense
  rw [show 4 * (j + 1) ^ 2 * (j + 1) = 4 * (j + 1) ^ 3 by ring] at h
  obtain ⟨t, ht⟩ := h
  have hpalette : 0 < 4 * (j + 1) ^ 3 := by positivity
  let : Inhabited (Fin (4 * (j + 1) ^ 3)) := ⟨⟨0, hpalette⟩⟩
  choose! f hf using ht
  obtain ⟨x, d, hd, hprog⟩ := hj f
  have hx : x ∈ Finset.Icc 1 (4 ^ j) := by simpa using (hprog 0 (by decide)).1
  obtain ⟨a, ha, he⟩ := hf x hx
  apply (apFree_iff (by decide : 1 < 4)).mp hfree
  refine ⟨a, d, hd, fun i hi => ?_⟩
  obtain ⟨hz, hc⟩ := hprog i hi
  obtain ⟨b, hb, he'⟩ := hf _ hz
  rw [hc] at he'
  have : a + i * d = b := by omega
  exact this ▸ hb
end OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R40.H2.R1.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R40.H2.R1.H2
-- END Erdos142.erdos_142.variants.lower.R40.H2.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R40.H3.R1
section

/-!
Pack extremizers on geometric scales into a single progression-free set. Its reciprocal
series controls the sum of the block densities, to which the monotone series test applies.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1

open Erdos142 Filter R_Erdos142_erdos_142_variants_lower_R40
open scoped Topology

/-- The five-term case of the reciprocal-sum theorem. -/
def H1 : Prop :=
  ∀ A : Set ℕ, A.IsAPOfLengthFree 5 → Summable (A.indicator (fun x => (x : ℝ)⁻¹))

/-- The monotone case of Olivier's theorem, stated using bounded partial sums. -/
def H2 : Prop :=
  ∀ u : ℕ → ℝ, (∀ j, 0 ≤ u j) → Antitone u →
    (∃ M : ℝ, ∀ n : ℕ, ∑ j ∈ Finset.range n, u j ≤ M) →
    Tendsto (fun j : ℕ => (j : ℝ) * u j) atTop (𝓝 0)

/-- Any five-term progression in the infinite union already lies in a finite union. -/
lemma free_shifted_union (B : ℕ → Finset ℕ) (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j))
    (hf : ∀ j, (B j : Set ℕ).IsAPOfLengthFree 5) :
    {x : ℕ | ∃ j : ℕ, x ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j))}.IsAPOfLengthFree 5 := by
  apply (apFree_iff (by decide : 1 < 5)).mpr
  rintro ⟨a, d, hd, h⟩
  have hm (i : Fin 5) : ∃ j : ℕ, a + i.val * d ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j)) :=
    h i i.isLt
  choose J hJ using hm
  have hfinite := shifted_blocks_free (by decide : 3 ≤ 5) (Finset.univ.image J) B hB hf
  apply (apFree_iff (by decide : 1 < 5)).mp hfinite
  refine ⟨a, d, hd, fun i hi => ?_⟩
  let t : Fin 5 := ⟨i, hi⟩
  exact Finset.mem_biUnion.mpr ⟨J t, Finset.mem_image_of_mem _ (Finset.mem_univ t), hJ t⟩

/-- A single reciprocal series bounds all partial sums of the extremal block densities. -/
lemma bounded_density_sums (hs : H1) :
    ∃ M : ℝ, ∀ n : ℕ, ∑ j ∈ Finset.range n, (r 5 (4 ^ j) : ℝ) / (4 : ℝ) ^ j ≤ M := by
  classical
  choose B hB hf hcard using fun j : ℕ => exists_maximizer (by decide : 1 < 5) (4 ^ j)
  let T (j : ℕ) := (B j).map (addLeftEmbedding (4 * 4 ^ j))
  let A : Set ℕ := {x | ∃ j, x ∈ T j}
  let w := A.indicator (fun x => (x : ℝ)⁻¹)
  have hw : Summable w := hs A (free_shifted_union B hB hf)
  have hw₀ (x : ℕ) : 0 ≤ w x := Set.indicator_nonneg (fun i _ => by positivity) x
  refine ⟨5 * ∑' x, w x, fun n => ?_⟩
  let I := Finset.range n
  have hmass (j : ℕ) : (r 5 (4 ^ j) : ℝ) / (4 : ℝ) ^ j ≤ 5 * ∑ x ∈ T j, w x := by
    have he (x : ℕ) (hx : x ∈ T j) : w x = (x : ℝ)⁻¹ :=
      Set.indicator_of_mem (show x ∈ A from ⟨j, hx⟩) _
    rw [Finset.sum_congr rfl he, hcard j]
    have h := shiftBlock_reciprocal_lower (hB j)
    rw [mul_comm (5 : ℝ), ← div_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 5)] at h
    simpa [T, mul_comm (5 : ℝ)] using h
  calc
    _ ≤ ∑ j ∈ I, 5 * ∑ x ∈ T j, w x := Finset.sum_le_sum (fun j _ => hmass j)
    _ = 5 * ∑ x ∈ I.biUnion T, w x := by
      rw [← Finset.mul_sum, Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint I B hB)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ (fun x _ => hw₀ x)) (by norm_num)
end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R40.H3.R1.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R40.H3.R1.H2
-- END Erdos142.erdos_142.variants.lower.R40.H3.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R40.H3.R1.H1.R1
section

/-!
Partition a finite reciprocal sum by the integer binary logarithm of each positive term.
The block starting at `2 ^ j` lies in `[1, 2 ^ (j + 2)]`, where the finite density
estimate applies even for `j = 0`. Dividing its cardinality bound by `2 ^ j` costs a
constant factor of four. This is the dyadic argument of the openai/math formalization
in `OAI.Combinatorics.Progressions.Results.Reciprocal`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1_H1_R1

open Erdos142 R_Erdos142_erdos_142_variants_lower_R40

/-- The length-five instance of the finite quantitative density bound in
Quasipolynomial Bounds for Arithmetic Progressions (Lean formulation). -/
def H1 : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ N : ℕ, 3 ≤ N →
    (r 5 N : ℝ) ≤ C * N * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η))

/-- On dyadic scales the log-log saving eventually dominates an inverse square. -/
def H2 : Prop :=
  ∀ c η : ℝ, 0 < c → 0 < η →
    Summable (fun j : ℕ =>
      Real.exp (-c * Real.log (Real.log ((2 : ℝ) ^ (j + 2))) ^ (1 + η)))
end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1_H1_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R40.H3.R1.H1.R1.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R40.H3.R1.H1.R1.H2
-- END Erdos142.erdos_142.variants.lower.R40.H3.R1.H1.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R40.H3.R3
section

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3

open Erdos142 Filter R_Erdos142_erdos_142_variants_lower_R40

/-- Cover the interval by translates of a given set, paying a logarithmic factor
in addition to the reciprocal of its density. Each point selects a covering translate. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (4 ^ j) → A.Nonempty →
    ∃ q : ℕ, (q : ℝ) * A.card ≤ 8 * j * (4 : ℝ) ^ j ∧
      ∃ t : Fin q → ℤ, ∃ c : ℕ → Fin q, ∀ x ∈ Finset.Icc 1 (4 ^ j),
        ∃ y ∈ A, (y : ℤ) = x + t (c x)

/-- Quantitative five-term van der Waerden bound at a quadratic number of
colors in the logarithm of the interval length. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ j : ℕ in atTop, ∀ q : ℕ, (q : ℝ) ≤ C * (j : ℝ) ^ 2 →
    ∀ c : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧
      ∀ i < 5, a + i * d ∈ Finset.Icc 1 (4 ^ j) ∧ c (a + i * d) = c a
end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3
end
-- STEP Erdos142.erdos_142.variants.lower.R40.H3.R3.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R40.H3.R3.H1
-- END Erdos142.erdos_142.variants.lower.R40.H3.R3

-- BEGIN Erdos142.erdos_142.variants.lower.R40.H4.R1
section

/-! Summing reciprocals over separated translates of extremizers controls the
series of their densities on intervals of length a power of four. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R40
open scoped Topology

/-- The reciprocal-sum theorem for the progression lengths in question. -/
def H1 : Prop :=
  ∀ A : Set ℕ, ¬ Summable (A.indicator (fun n => (n : ℝ)⁻¹)) →
    ∀ k : ℕ, 6 ≤ k → ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- The terms of a decreasing nonnegative convergent series are little-o of 1/n. -/
def H2 : Prop :=
  ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) → Antitone f → Summable f →
    Tendsto (fun n : ℕ => (n : ℝ) * f n) atTop (𝓝 0)

/-- Any finite progression in the infinite union would already occur in a finite union. -/
lemma shifted_union_free {k : ℕ} (hk : 3 ≤ k) (B : ℕ → Finset ℕ)
    (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j))
    (hf : ∀ j, (B j : Set ℕ).IsAPOfLengthFree k) :
    ({x : ℕ | ∃ j : ℕ, x ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j))}).IsAPOfLengthFree k := by
  apply (apFree_iff (by omega : 1 < k)).2
  rintro ⟨a, d, hd, h⟩
  choose! J hJ using h
  let I := (Finset.range k).image J
  apply (apFree_iff (by omega : 1 < k)).1 (shifted_blocks_free hk I B hB hf)
  refine ⟨a, d, hd, fun i hi => ?_⟩
  exact Finset.mem_biUnion.mpr
    ⟨J i, Finset.mem_image_of_mem J (Finset.mem_range.mpr hi), hJ i hi⟩
end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R40.H4.R1.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R40.H4.R1.H2
-- END Erdos142.erdos_142.variants.lower.R40.H4.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R40.H4.R1.H1.R1
section

/-! Cauchy condensation converts sparse finite density estimates into a summable bound
for the prefix densities of any progression-free set. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R40

/-- An inverse-square density bound is needed only at the scales indexed by powers of two. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ᶠ t : ℕ in atTop,
    4 ^ t * r k (4 ^ (2 ^ t)) ≤ 4 ^ (2 ^ t)

/-- Convergence of the prefix densities on geometric scales controls reciprocal mass. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) [DecidablePred (· ∈ A)],
    Summable (fun j : ℕ =>
      (((Finset.Icc 1 (4 ^ j)).filter (· ∈ A)).card : ℝ) / (4 : ℝ) ^ j) →
    Summable (A.indicator (fun n => (n : ℝ)⁻¹))
end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R40.H4.R1.H1.R1.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R40.H4.R1.H1.R1.H2
-- END Erdos142.erdos_142.variants.lower.R40.H4.R1.H1.R1

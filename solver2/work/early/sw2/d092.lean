import Mathlib
import FormalConjectures.ErdosProblems.«142»
set_option maxHeartbeats 40000

-- ANC R Erdos142.erdos_142.variants.lower.R31
section

/-!
# Reduction Erdos142.erdos_142.variants.lower.R31

A fresh decomposition of the known logarithmic little-o bound for the extremal
cardinality `r k N`. Unlike the power-saving splits (R1, R5, R8), the reciprocal
and progression splits (R2), the window-mass split (R3), the single dyadic
weighted split (R9) or the residue-class splits (R10, R11), here the real
analytic content is split according to the *parity of the progression length*:
H1 carries the weighted dyadic decay for even lengths k >= 4, H2 the same decay
for odd lengths k >= 3, and H3 is the structural monotonicity in the interval
length. The transfer from powers of two to every length, and the elementary
length-two bound, are proved below.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- Weighted dyadic densities tend to zero for every even progression length at least four. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 0 →
    Tendsto (fun j : ℕ => (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) atTop (𝓝 0)

/-- Weighted dyadic densities tend to zero for every odd progression length at least three. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
    Tendsto (fun j : ℕ => (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) atTop (𝓝 0)

/-- The extremal cardinality is monotone in the interval length. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Monotone (r k)

/-- A set free of two-term progressions has at most one element. -/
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

/-- The elementary two-term case. -/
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

/-- Weighted decay on powers of two transfers to the logarithmic scale. -/
lemma littleO_of_powers_of_two (f : ℕ → ℕ) (hmono : Monotone f)
    (hd : Tendsto (fun j : ℕ => (j : ℝ) * ((f (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) atTop (𝓝 0)) :
    (fun N => (f N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / log (N : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hconst : 0 < ε / (2 * log 2) := by positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds hconst))
  filter_upwards [eventually_ge_atTop (2 ^ J), eventually_gt_atTop (1 : ℕ)] with N hlarge hN
  let m := Nat.log 2 N + 1
  have hm : J ≤ m := (Nat.le_log_of_pow_le (by decide) hlarge).trans (Nat.le_succ _)
  have hdy := (hJ m hm).le
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hupper : N ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hupperR : (N : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hupper
  have hceil : (2 : ℝ) ^ m ≤ 2 * N := by
    have hfloor := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    dsimp [m]
    rw [pow_succ, mul_comm]
    gcongr
    exact_mod_cast hfloor
  have hfn : (f N : ℝ) ≤ (f (2 ^ m) : ℝ) := by exact_mod_cast hmono hupper
  have hlogN : log (N : ℝ) ≤ (m : ℝ) * log 2 := by
    simpa only [log_pow] using log_le_log hNpos hupperR
  have hpos : 0 < (2 : ℝ) ^ m := by positivity
  have hscale : 0 < 2 * log 2 := by positivity
  change (m : ℝ) * ((f (2 ^ m) : ℝ) / (2 : ℝ) ^ m) ≤ ε / (2 * log 2) at hdy
  rw [← mul_div_assoc] at hdy
  have hproduct := (div_le_div_iff₀ hpos hscale).mp hdy
  have hcap : (f (2 ^ m) : ℝ) * ((m : ℝ) * log 2) ≤ ε * N := by
    nlinarith only [hproduct, mul_le_mul_of_nonneg_left hceil hε.le]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
  apply (le_div_iff₀ hNlog).mpr
  calc
    (f N : ℝ) * log (N : ℝ) ≤ (f (2 ^ m) : ℝ) * ((m : ℝ) * log 2) := by gcongr
    _ ≤ ε * N := hcap
end OMA.R_Erdos142_erdos_142_variants_lower_R31
end

-- BEGIN Erdos142.erdos_142.variants.lower.R31.H1.R1
section

/-!
At scale `N = 2 ^ j`, cover the interval by translates of any set of
density greater than `1 / j ^ 2`. A monochromatic progression in the
coloring by translates pulls back to a progression in the original set
with the same common difference. This gives the upper bound `1 / j`
for the weighted extremal density.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1

open Erdos142 Filter
open scoped Topology

/-- Cover the interval by translates of a set of density greater than
the inverse square of its dyadic exponent. The color picks a covering
translate for each point. Random shifts from 0 through twice the interval
length give this bound by a union bound over the uncovered points. -/
def H1 : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ j) →
    2 ^ j < A.card * j ^ 2 →
    ∃ (shift : Fin (j ^ 4) → ℕ) (color : ℕ → Fin (j ^ 4)),
      ∀ x ∈ Finset.Icc 1 (2 ^ j), ∃ b ∈ A, b + shift (color x) = x + 2 ^ j

/-- The quantitative van der Waerden bound needed for the cover.
For fixed even length `k ≥ 4`, eventually `W(k, j ^ 4) ≤ 2 ^ j`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 0 → ∀ᶠ j : ℕ in atTop,
    ∀ color : ℕ → Fin (j ^ 4), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (2 ^ j) ∧ color (a + i * d) = color a

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)
end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R31.H1.R1.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R31.H1.R1.H1
-- END Erdos142.erdos_142.variants.lower.R31.H1.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R31.H1.R2
section

/-! # Dyadic decay from uniform harmonic tails and translation averaging

Credit: @bennybuoy
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2

open Erdos142 Filter Finset
open scoped Topology

/-- Uniform harmonic tails for finite progression-free sets. This is the
qualitative form of Corollary 11.5 of Quasipolynomial Bounds for Arithmetic
Progressions, restricted to the lengths needed here. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 0 → ∀ ε : ℝ, 0 < ε → ∃ m : ℕ,
    ∀ A : Finset ℕ, (∀ a ∈ A, 2 ^ m ≤ a) → (A : Set ℕ).IsAPOfLengthFree k →
      ∑ a ∈ A, (a : ℝ)⁻¹ < ε

/-- Weighted translation averaging on an interval. Intersect the test set
with integer translates of an extremizer in [1,N]. Each test point occurs
in exactly as many translates as the extremizer has points, and at most
2N translates meet the interval. -/
def H2 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 0 < N → ∀ T : Finset ℕ, T ⊆ Icc 1 N →
    ∀ w : ℕ → ℝ, (∀ x ∈ T, 0 ≤ w x) →
      ∃ A : Finset ℕ, A ⊆ T ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
        (r k N : ℝ) / N * (∑ x ∈ T, w x) ≤ 2 * ∑ a ∈ A, w a

lemma harmonic_block (b : ℕ) (hb : 0 < b) :
    (1 / 2 : ℝ) ≤ ∑ x ∈ Ico b (b * 2), (x : ℝ)⁻¹ := by
  calc
    (1 / 2 : ℝ) = (b : ℝ) * ((b * 2 : ℕ) : ℝ)⁻¹ := by
      push_cast
      field_simp
    _ = ∑ _x ∈ Ico b (b * 2), ((b * 2 : ℕ) : ℝ)⁻¹ := by
      simp [Nat.card_Ico, show b * 2 - b = b by omega]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hx
      exact inv_anti₀ (by exact_mod_cast hb.trans_le hlo) (by exact_mod_cast hhi.le)

lemma harmonic_window (m j : ℕ) (hmj : m ≤ j) :
    ((j : ℝ) - m) / 2 ≤ ∑ x ∈ Ico ((2 : ℕ) ^ m) (2 ^ j), (x : ℝ)⁻¹ := by
  induction j, hmj using Nat.le_induction with
  | base => simp
  | succ j hmj ih =>
    have hb := harmonic_block (2 ^ j) (by positivity)
    rw [pow_succ, ← sum_Ico_consecutive (fun x : ℕ => (x : ℝ)⁻¹)
      (Nat.pow_le_pow_right (by decide) hmj) (show 2 ^ j ≤ 2 ^ j * 2 by omega)]
    push_cast
    linarith
end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2
end
-- STEP Erdos142.erdos_142.variants.lower.R31.H1.R2.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R31.H1.R2.H2
-- END Erdos142.erdos_142.variants.lower.R31.H1.R2

-- BEGIN Erdos142.erdos_142.variants.lower.R31.H2.R1
section

/-! A maximal packing of disjoint three-term progressions leaves a remainder
controlled by the quantitative Roth estimate. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1

open Erdos142 Filter Finset
open scoped Topology

/-- The quantitative Roth estimate at dyadic lengths. -/
def H1 : Prop :=
  Tendsto (fun j : ℕ => (j : ℝ) * ((r 3 (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) atTop (𝓝 0)

/-- The long-progression estimate restricted to unions of disjoint three-term progressions. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k % 2 = 1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j : ℕ in atTop, ∀ F : Finset (Finset ℕ),
      (∀ T ∈ F, (T : Set ℕ).IsAPOfLength 3) →
      (F : Set (Finset ℕ)).PairwiseDisjoint id →
      F.biUnion id ⊆ Icc 1 (2 ^ j) →
      ((F.biUnion id : Finset ℕ) : Set ℕ).IsAPOfLengthFree k →
      (j : ℝ) * (((F.biUnion id).card : ℝ) / (2 : ℝ) ^ j) < ε

/-- Greedily remove triples until the remainder is three-term-progression-free. -/
lemma pack_triples (S : Finset ℕ) :
    ∃ (F : Finset (Finset ℕ)) (R : Finset ℕ),
      (∀ T ∈ F, (T : Set ℕ).IsAPOfLength 3) ∧
      (F : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (R : Set ℕ).IsAPOfLengthFree 3 ∧ F.biUnion id ∪ R = S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : (S : Set ℕ).IsAPOfLengthFree 3
    · exact ⟨∅, S, by simp, by simp, h, by simp⟩
    unfold Set.IsAPOfLengthFree at h
    push Not at h
    obtain ⟨A, hAS, hAP, _⟩ := h
    have hfin := S.finite_toSet.subset hAS
    let T := hfin.toFinset
    have hcoe : (T : Set ℕ) = A := hfin.coe_toFinset
    have hTS : T ⊆ S := by simpa only [← coe_subset, hcoe] using hAS
    have hTAP : (T : Set ℕ).IsAPOfLength 3 := hcoe ▸ hAP
    have hT : T.Nonempty := by
      by_contra! he
      rw [he, coe_empty] at hTAP
      exact Set.not_isAPOfLength_empty (by decide) hTAP
    obtain ⟨F, R, hF, hd, hR, hcover⟩ := ih (S \ T) (sdiff_ssubset hTS hT)
    refine ⟨insert T F, R, ?_, ?_, hR, ?_⟩
    · simpa only [forall_mem_insert] using And.intro hTAP hF
    · rw [coe_insert]
      apply hd.insert
      intro U hU _
      apply Finset.disjoint_left.mpr
      intro x hxT hxU
      have hx : x ∈ F.biUnion id ∪ R :=
        mem_union_left _ (mem_biUnion.mpr ⟨U, hU, hxU⟩)
      rw [hcover] at hx
      exact (mem_sdiff.mp hx).2 hxT
    · rw [biUnion_insert, union_assoc, hcover]
      exact sup_sdiff_cancel_right hTS

lemma bounded_cards (k N : ℕ) :
    BddAbove {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨N, ?_⟩
  rintro _ ⟨S, hS, _, rfl⟩
  exact (card_mono hS).trans_eq (Nat.card_Icc 1 N)

lemma extremizer (k N : ℕ) (hk : 3 ≤ k) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  let cards := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hne : cards.Nonempty := by
    refine ⟨0, ∅, empty_subset _, ?_, rfl⟩
    intro A hA hAP
    have he : A = ∅ := Set.eq_empty_of_subset_empty (by simpa using hA)
    subst A
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast (show 0 < k by omega)) hAP).elim
  obtain ⟨S, hS, hfree, hc⟩ := Nat.sSup_mem hne (bounded_cards k N)
  exact ⟨S, hS, hfree, hc⟩
end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R31.H2.R1.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R31.H2.R1.H1
-- END Erdos142.erdos_142.variants.lower.R31.H2.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R31.H2.R2
section

/-!
On each block [2^m, 2^(m+1)) give every point weight (m+1)/2^m.
The block has total weight m+1. Averaging translates of an extremizer
against the first j blocks yields a progression-free set with weight
at least its density times j(j+1)/4.

The uniform bound in H1 follows by the dyadic summation argument in
section 9 of Quasipolynomial Bounds for Arithmetic Progressions.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2

open Erdos142 Filter Finset
open scoped Topology

/-- Uniform logarithmically weighted harmonic bound for progression-free sets.
On the m-th dyadic block the weight is constant and comparable to log(2+n)/n.
The stretched exponential density bound makes the sum of the block bounds finite. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ C : ℝ, ∀ B : Finset ℕ,
    (B : Set ℕ).IsAPOfLengthFree k →
    (∑ n ∈ B, ((Nat.log 2 n : ℝ) + 1) / (2 : ℝ) ^ Nat.log 2 n) ≤ C

/-- Weighted averaging of translates inside an interval. Summing the overlap over
all displacements counts each pair once, with fewer than 2N displacements. -/
def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N →
    ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
    ∃ (B : Finset ℕ) (s t : ℕ), B ⊆ Ico 1 N ∧
      (∀ b ∈ B, ∃ a ∈ A, b + s = a + t) ∧
      (A.card : ℝ) * (∑ n ∈ Ico 1 N, w n) ≤ 2 * (N : ℝ) * ∑ b ∈ B, w b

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

lemma translated_subset_free {A B : Finset ℕ} {s t k : ℕ} (hk : 1 < k)
    (hf : (A : Set ℕ).IsAPOfLengthFree k)
    (hshift : ∀ b ∈ B, ∃ a ∈ A, b + s = a + t) :
    (B : Set ℕ).IsAPOfLengthFree k := by
  rw [apFree_iff hk] at hf ⊢
  rintro ⟨b, d, hd, hb⟩
  obtain ⟨a, _, ha⟩ := hshift b (by simpa using hb 0 (by omega))
  refine hf ⟨a, d, hd, fun i hi => ?_⟩
  obtain ⟨a', ha', heq⟩ := hshift _ (hb i hi)
  exact (show a + i * d = a' by omega) ▸ ha'

lemma dyadic_weight_mass (j : ℕ) :
    (∑ n ∈ Ico 1 (2 ^ j), ((Nat.log 2 n : ℝ) + 1) / (2 : ℝ) ^ Nat.log 2 n) =
      (j : ℝ) * (j + 1) / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hblock : (∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)),
        ((Nat.log 2 n : ℝ) + 1) / (2 : ℝ) ^ Nat.log 2 n) = (j : ℝ) + 1 := by
      calc
        _ = ∑ _n ∈ Ico (2 ^ j : ℕ) (2 ^ (j + 1)), ((j : ℝ) + 1) / 2 ^ j := by
          apply sum_congr rfl
          intro n hn
          rw [Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp hn).1 (mem_Ico.mp hn).2]
        _ = _ := by
          have hcard : (Ico (2 ^ j : ℕ) (2 ^ (j + 1))).card = 2 ^ j := by
            rw [Nat.card_Ico, pow_succ]
            omega
          simp only [sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp
    rw [← sum_Ico_consecutive _ (Nat.one_le_pow j 2 (by decide))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j)), ih, hblock]
    push_cast
    ring
end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2
end 9
end
-- STEP Erdos142.erdos_142.variants.lower.R31.H2.R2.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R31.H2.R2.H2
-- END Erdos142.erdos_142.variants.lower.R31.H2.R2

-- ANC R Erdos142.erdos_142.variants.lower.R32
section

/-!
# Reduction Erdos142.erdos_142.variants.lower.R32

A fresh split of Erdős problem 142 (lower), distinct from the splits already used:
R1 (power saving for k=3 and separately for every k>=4), R2 (divergent reciprocal
blocks), R3/R9 (dyadic windows / weighted dyadic densities), R8/R20/R22
(Roth plus antitonicity or big-O comparison), R10/R31 (parity of k), R11/R50
(residues mod 4), R12 (prime versus composite), R21 (regime k=2 / k=3 / k>=4),
R30 (residues mod 3) and R41 (absolute length threshold). Here the range k>=3 is
partitioned by divisibility by 5: H1 is one positive logarithmic power saving
valid simultaneously for every multiple of 5, and H2 is one such saving valid
simultaneously for every non-multiple of 5. The degenerate length k=2 is settled
by the elementary counting bound. Both families are genuine, independent
subproblems and neither hypothesis mentions the target, main or the other one.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- A positive logarithmic power saving, uniform over all progression lengths k>=3 that are multiples of 5. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → 5 ∣ k → ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

/-- A positive logarithmic power saving, uniform over all progression lengths k>=3 that are not multiples of 5. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → ¬ 5 ∣ k → ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

lemma card_bound_two (N : ℕ) : r 2 N ≤ 1 := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro A hA hAP
    have hEmpty : A = ∅ := Set.subset_empty_iff.mp (by simpa using hA)
    exact (Set.not_isAPOfLength_empty (by decide) (hEmpty ▸ hAP)).elim
  · rintro m ⟨A, _, hA, rfl⟩
    by_contra! hLarge
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hLarge
    have hf (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) : False := by
      have hSub : ({x, y} : Set ℕ) ⊆ (A : Set ℕ) := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      have hTwo := hA _ hSub (Nat.isAPOfLength_pair hxy)
      exact (by decide : ¬ ((2 : ℕ) : ℕ∞) ≤ 1) hTwo
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hf a b ha hb hlt
    · exact hf b a hb ha hgt

lemma of_power_saving (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)) :
    (fun N ↦ (r k N : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) / log (N : ℝ)) := by
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ (-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp hLog
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hbound, hLog.eventually (eventually_gt_atTop (0 : ℝ)),
    hPow.eventually (gt_mem_nhds hc)] with N hN hLogN hSmall
  have hPos : 0 < log (N : ℝ) := hLogN
  have hNN : 0 ≤ (N : ℝ) / log (N : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hNN]
  calc
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε) := hN
    _ = log (N : ℝ) ^ (-ε) * ((N : ℝ) / log (N : ℝ)) := by
      rw [rpow_add hPos, rpow_one, rpow_neg hPos.le]
      field_simp
    _ ≤ c * ((N : ℝ) / log (N : ℝ)) := mul_le_mul_of_nonneg_right hSmall.le hNN

lemma two_littleO :
    (fun N ↦ (r 2 N : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) / log (N : ℝ)) := by
  have hT : Tendsto (fun N : ℕ ↦ log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hT.eventually (gt_mem_nhds hc), eventually_gt_atTop (1 : ℕ)] with N hN hLarge
  have hOne : 1 < (N : ℝ) := by exact_mod_cast hLarge
  have hPos : 0 < log (N : ℝ) := log_pos hOne
  have hNat : 0 < (N : ℝ) := zero_lt_one.trans hOne
  have hcard : (r 2 N : ℝ) ≤ 1 := by exact_mod_cast card_bound_two N
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  apply hcard.trans
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hPos).mpr
  simpa using ((div_lt_iff₀ hNat).mp hN).le
end OMA.R_Erdos142_erdos_142_variants_lower_R32
end

-- BEGIN Erdos142.erdos_142.variants.lower.R32.H1.R1
section

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1

open Erdos142 Filter Real

/-- For each requested density, it suffices to find one interval of controlled length.
The quasipolynomial Szemerédi bound gives such a witness already near exp(m). -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → 5 ∣ k → ∀ᶠ m : ℕ in atTop,
    ∃ M : ℕ, 0 < M ∧ log (M : ℝ) ≤ m ∧ r k M * m ^ 3 ≤ M

/-- Partition into full blocks of length M and at most one shorter block.
Translation into the first block preserves progression-freeness. -/
def H2 : Prop :=
  ∀ k M N : ℕ, 3 ≤ k → 0 < M → M ≤ N →
    r k N ≤ (N / M + 1) * r k M

lemma transfer (hblocks : H2) {k M N m : ℕ} (hk : 3 ≤ k)
    (hM : 0 < M) (hMN : M ≤ N) (hsparse : r k M * m ^ 3 ≤ M) :
    r k N * m ^ 3 ≤ N + N := by
  calc
    r k N * m ^ 3 ≤ ((N / M + 1) * r k M) * m ^ 3 :=
      Nat.mul_le_mul_right _ (hblocks k M N hk hM hMN)
    _ = (N / M + 1) * (r k M * m ^ 3) := Nat.mul_assoc _ _ _
    _ ≤ (N / M + 1) * M := Nat.mul_le_mul_left _ hsparse
    _ = N / M * M + M := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ N + N := Nat.add_le_add (Nat.div_mul_le_self _ _) hMN
end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R32.H1.R1.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R32.H1.R1.H2
-- END Erdos142.erdos_142.variants.lower.R32.H1.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R32.H2.R1
section

/-!
One witness length at each dyadic density gives a bound at every sufficiently
large length by interval covering. Choosing the density exponent before the
progression length gives the same logarithmic saving for every eligible length.
The interpolation follows variants.lower.R1.H2.R14.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1

open Erdos142 Filter Real

/-- Covering a long interval by blocks of length M transfers an upper bound
on the extremal density at M to every larger scale, within a factor of two. -/
def H1 : Prop :=
  ∀ k M N : ℕ, M ≤ N → r k N * M ≤ 2 * (r k M * N)

/-- At each sufficiently small dyadic density, one interval length suffices.
The exponent c is common to all eligible progression lengths. -/
def H2 : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ k : ℕ, 3 ≤ k → ¬ 5 ∣ k → ∀ᶠ i : ℕ in atTop,
    ∃ M : ℕ, 0 < M ∧ log (M : ℝ) ^ c ≤ (2 : ℝ) ^ i ∧ 2 ^ i * r k M ≤ M

/-- Interpolate from the witness at density 2⁻ⁱ to a length whose
logarithm to the power c lies between successive powers of two. -/
lemma saving_of_witness {k : ℕ} {c : ℝ} (hc : 1 < c) (hDens : H1) {i N N' : ℕ}
    (hN : 0 < N) (hlogN : log (N : ℝ) ^ c ≤ (2 : ℝ) ^ i) (hrN : 2 ^ i * r k N ≤ N)
    (hN' : 0 < N') (hx1 : 1 ≤ log (N' : ℝ)) (hx4 : 4 ≤ log (N' : ℝ) ^ ((c - 1) / 2))
    (hlow : (2 : ℝ) ^ i ≤ log (N' : ℝ) ^ c) (hupp : log (N' : ℝ) ^ c < (2 : ℝ) ^ (i + 1)) :
    (r k N' : ℝ) ≤ (N' : ℝ) / log (N' : ℝ) ^ (1 + (c - 1) / 2) := by
  have hxpos : 0 < log (N' : ℝ) := by linarith
  have hNN' : N ≤ N' := by
    have h1 : log (N : ℝ) ≤ log (N' : ℝ) :=
      (Real.rpow_le_rpow_iff (Real.log_natCast_nonneg N) hxpos.le (by linarith)).mp
        (hlogN.trans hlow)
    have h2 : (N : ℝ) ≤ (N' : ℝ) :=
      (Real.log_le_log_iff (by exact_mod_cast hN) (by exact_mod_cast hN')).mp h1
    exact_mod_cast h2
  have hnat : r k N' * 2 ^ i ≤ 2 * N' := by
    apply Nat.le_of_mul_le_mul_right _ hN
    calc r k N' * 2 ^ i * N = 2 ^ i * (r k N' * N) := by ring
      _ ≤ 2 ^ i * (2 * (r k N * N')) := Nat.mul_le_mul_left _ (hDens k N N' hNN')
      _ = 2 * N' * (2 ^ i * r k N) := by ring
      _ ≤ 2 * N' * N := Nat.mul_le_mul_left _ hrN
  have hreal : (r k N' : ℝ) * (2 : ℝ) ^ i ≤ 2 * (N' : ℝ) := by exact_mod_cast hnat
  have hP : 0 < log (N' : ℝ) ^ (1 + (c - 1) / 2) := Real.rpow_pos_of_pos hxpos _
  have hsplit : log (N' : ℝ) ^ c =
      log (N' : ℝ) ^ (1 + (c - 1) / 2) * log (N' : ℝ) ^ ((c - 1) / 2) := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have h4P : 4 * log (N' : ℝ) ^ (1 + (c - 1) / 2) ≤ 2 * (2 : ℝ) ^ i := by
    have hmul := mul_le_mul_of_nonneg_left hx4 hP.le
    rw [pow_succ] at hupp
    linarith
  have hr0 : (0 : ℝ) ≤ (r k N' : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hP]
  nlinarith [mul_le_mul_of_nonneg_left h4P hr0]
end OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R32.H2.R1.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R32.H2.R1.H1
-- END Erdos142.erdos_142.variants.lower.R32.H2.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R4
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
-- STEP Erdos142.erdos_142.variants.lower.R4.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R4.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H2
-- END Erdos142.erdos_142.variants.lower.R4

-- BEGIN Erdos142.erdos_142.variants.lower.R4.H1.R1
section

/-! Translation averaging lets one choose the shape of a finite test set for
each inverse density t. If its largest element is at most exp (t ^ a), choosing
t = (log N) ^ (1 / a) fits the test set into the interval and bounds r k N by
2N / t. The strict inequality a < 1 absorbs the factor two.

Conversely, a bound with logarithmic exponent p > 1 predicts such test sets:
choose 1 / p < a < 1 and take the full interval through the integer part of
exp (t ^ a). Its logarithm is asymptotic to t ^ a, so its p-th power eventually
exceeds t. The construction hypothesis also allows smaller, irregular sets. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1

open Erdos142 Filter Real

/-- Count pairs from an extremal progression-free set and B by their integer
difference. There are at most 2N differences, and the B-coordinates in each
fiber form a translate of a progression-free set. -/
def H1 : Prop :=
  ∀ (k N : ℕ) (B : Finset ℕ), 3 ≤ k → B ⊆ Finset.Icc 1 N →
    r k N * B.card ≤ (2 * N) * B.maxAPFreeCard k

/-- At each sufficiently large inverse density t, find one finite set B in
which every progression-free subset occupies at most a 1/t fraction.
The cost of the construction is measured by the largest element of B. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ᶠ t : ℝ in atTop,
    ∃ B : Finset ℕ, B.Nonempty ∧ (∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ exp (t ^ a)) ∧
      t * (B.maxAPFreeCard k : ℝ) ≤ (B.card : ℝ)
end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R4.H1.R1.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H1.R1.H1
-- END Erdos142.erdos_142.variants.lower.R4.H1.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R4.H1.R12
section

/-!
# Finitary to infinitary: a universal progression-free set

`R4.H1` is a uniform statement: one exponent `ε` and one threshold in `N` must work for all
subsets of `[1, N]` without `k`-term progressions at once. This reduction shows that it follows
from a statement about each single infinite set `A ⊆ ℕ` without `k`-term progressions, in which
both the exponent and the threshold may depend on `A` (`H2`).

The bridge is `H1`: for every `k ≥ 3` there is one set `A` without `k`-term progressions whose
counting function dominates the extremal function at every scale, `r_k(N) ≤ |A ∩ [1, 20 N]|`
for all `N`. One places a translate of an extremal subset of `[1, 4 ^ j]` into the block
`(4 * 4 ^ j, 5 * 4 ^ j]`; the blocks are so far apart that a progression with at least three
terms cannot meet two of them, and for `N ≥ 1` the block with `4 ^ (j - 1) ≤ N < 4 ^ j` lies in
`[1, 20 N]`. The restriction `k ≥ 3` is necessary, since two blocks already contain a two-term
progression. The same packing of extremizers is carried out inline in the proofs of the merged
reductions `lower.R2` and `lower.R1.H2.R4` (their hypothesis `H2` is the bare packing lemma);
here the outcome of the construction, the universal set together with its count, is isolated as
a statement of its own.

Applying `H2` to this single set and pulling the eventual bound back along `N ↦ 20 N` gives
`r_k(N) ≤ 20 N / (log N) ^ (1 + ε)` for large `N`, and the constant `20` is absorbed by
lowering the exponent to `1 + ε / 2`.

`H2` is not a weakening of the node: it is equivalent to `R4.H1`. Indeed `A ∩ [1, N]` is a
subset of `[1, N]` without `k`-term progressions, so `R4.H1` gives `H2` with the same `ε`. What
changes is the quantifier structure (for every `A` there is `ε` such that eventually in `N`),
which is the weakest possible one; this is the analogue of the equivalence between the finitary
and the infinitary form of Szemerédi's theorem. `H2` is open for `k ≥ 4` and holds for `k = 3`
by the theorem of Kelley and Meka.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12

open Erdos142 Filter Real

/-- A universal set: no `k`-term progression, yet at least `r_k(N)` elements up to `20 N`. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ A : Set ℕ,
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) ∧
    ∀ N : ℕ, r k N ≤ (A ∩ Set.Icc 1 (20 * N)).ncard

/-- The power saving beyond one logarithm for the counting function of each single set of
naturals without `k`-term progressions; exponent and threshold may depend on the set. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ A : Set ℕ,
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      ((A ∩ Set.Icc 1 N).ncard : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)
end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12
end
-- STEP Erdos142.erdos_142.variants.lower.R4.H1.R12.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H1.R12.H1
-- END Erdos142.erdos_142.variants.lower.R4.H1.R12

-- BEGIN Erdos142.erdos_142.variants.lower.R4.H1.R13
section

/-!
# The power saving is a weighted dyadic summability

For a fixed length `k`, a saving of `(log N) ^ (1 + ε)` for `r_k(N)` is equivalent to the
convergence, for some `ε > 0`, of the weighted dyadic density series
`∑ j, j ^ ε * r_k(2 ^ j) / 2 ^ j`. (Without the weight this is the Erdős–Turán type series of
Green–Tao, New bounds for Szemerédi's theorem III, and Tao–Vu, Exercise 10.0.6, which only gives
`r_k(N) = o(N / log N)`; the weight `j ^ ε` is exactly the price of a power saving.)

The reduction proves the direction that matters, summability implies the pointwise bound, from
two elementary lemmas kept as separate hypotheses:

* `H1`: `r_k` is monotone and subadditive in `N`, for every `k` (also `k = 0, 1`, where
  `r_k(N) = N`). Hence the dyadic densities `r_k(2 ^ j) / 2 ^ j` are nonincreasing.
* `H2`: a weighted Olivier theorem. If `a_j ≥ 0` is nonincreasing and `∑ j ^ ε * a_j` converges,
  then `j ^ (1 + ε) * a_j → 0` (`ε = 0` is the classical statement `j * a_j → 0`).
* `H3` (the hard core, open for `k ≥ 4`): the weighted dyadic series converges.

In `main`, `H1` and `H2` turn `H3` into `r_k(2 ^ j) ≤ 2 ^ j / (2 * j ^ (1 + ε))` for large `j`;
with `j = ⌊log₂ N⌋ + 1` one has `N < 2 ^ j ≤ 2 * N` and `log N ≤ j`, so monotonicity gives
`r_k(N) ≤ N / (log N) ^ (1 + ε)` with the same exponent `ε`. Conversely the target with exponent
`ε` gives `H3` with `ε / 2`, since then the `j`-th term is `O(j ^ (-1 - ε / 2))`; so `H3` is not
stronger than the target.

The mechanism (subadditivity, antitone dyadic densities, a condensation tail estimate, dyadic
interpolation) is the one used inline, for the unweighted series and for the weight `j`, in the
reductions lower.R2 and lower.R1.H2.R4 of this problem; here it is stated for a general
weight `j ^ ε`, directly on `r_k`, with the two lemmas isolated.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13

open Erdos142 Filter Real
open scoped Topology

/-- The extremal function is monotone and subadditive in the length of the interval. -/
def H1 : Prop :=
  ∀ k M N : ℕ, r k M ≤ r k (M + N) ∧ r k (M + N) ≤ r k M + r k N

/-- Weighted Olivier theorem: a nonincreasing nonnegative sequence whose series with weight
`j ^ ε` converges decays faster than `j ^ (-(1 + ε))`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℝ) (ε : ℝ), 0 ≤ ε → (∀ j, 0 ≤ a j) → Antitone a →
    Summable (fun j : ℕ => (j : ℝ) ^ ε * a j) →
    Tendsto (fun j : ℕ => (j : ℝ) ^ (1 + ε) * a j) atTop (𝓝 0)

/-- The dyadic density series converges even with a small power weight. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ ε : ℝ, 0 < ε ∧
    Summable (fun j : ℕ => (j : ℝ) ^ ε * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j))
end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13
end
-- STEP Erdos142.erdos_142.variants.lower.R4.H1.R13.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H1.R13.H1
-- STEP Erdos142.erdos_142.variants.lower.R4.H1.R13.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H1.R13.H2
-- END Erdos142.erdos_142.variants.lower.R4.H1.R13

-- BEGIN Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R1
section

/-!
H1 is a weighted p-series lemma: for every positive epsilon the product
j^epsilon * j^(-(1+2*epsilon)) is summable, since the combined exponent is
-(1+epsilon), strictly below -1. H2 retains an eventual pointwise dyadic
density bound with that exponent. Multiplying this bound by j^epsilon
and applying H1 proves weighted summability. No fixed power saving is
imposed: epsilon may depend on the progression length.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Summable (fun j : ℕ => (j : ℝ) ^ ε * (j : ℝ) ^ (-(1 + 2 * ε)))

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j : ℕ in atTop,
    (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j ≤ (j : ℝ) ^ (-(1 + 2 * ε))
end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R1.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R1.H1
-- END Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R1.H2.R1
section

/-!
H1 absorbs a constant prefactor into a smaller polynomial decay exponent:
C*j^(-(1+2*epsilon)) <= j^(-(1+epsilon)) eventually. H2 retains the open
dyadic pointwise density bound, allowing a positive constant prefactor.
Main applies H1 and halves epsilon to recover the parent's normalization.
The underlying progression-free density estimate remains a hypothesis.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R1
open Erdos142 Filter Real

def H1 : Prop :=
  ∀ ε C : ℝ, 0 < ε → 0 < C → ∀ᶠ j : ℕ in atTop,
    C * (j : ℝ) ^ (-(1 + 2 * ε)) ≤ (j : ℝ) ^ (-(1 + ε))

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j ≤ C * (j : ℝ) ^ (-(1 + 2 * ε))
end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R1.H2.R1.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R1.H2.R1.H1
-- END Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R1.H2.R1

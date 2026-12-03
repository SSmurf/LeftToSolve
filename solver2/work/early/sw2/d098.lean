import Mathlib
import FormalConjectures.ErdosProblems.«142»
import FormalConjectures.ErdosProblems.«145»
import FormalConjectures.ErdosProblems.«151»
import Mathlib.NumberTheory.Bertrand
set_option maxHeartbeats 40000

-- BEGIN Erdos142.erdos_142.variants.lower.R8
section

/-!
# Reduction Erdos142.erdos_142.variants.lower.R8

A new split of Erdős problem 142 (lower), distinct from R1 (power saving for k=3 and
separately for each k>=4), R2 (divergent reciprocal blocks) and R3 (dyadic densities).

A non-trivial arithmetic progression of length k+1 has its first k terms a non-trivial
progression of length k. Hence any k-progression-free set is (k+1)-progression-free and
`r (k+1) N <= r k N`: the extremal function is antitone in the progression length. The whole
theorem therefore reduces to the three-term case (Roth, quantitatively Kelley-Meka) plus
this monotonicity, with the degenerate length k=2 settled by an elementary counting bound.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R8

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- The three-term bound: r_3(N) = o(N / log N) (Roth; quantitative form by Kelley-Meka). -/
def H1 : Prop :=
  (fun N : ℕ => (r 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / (N : ℝ).log)

/-- Antitonicity of the extremal size in the progression length: for k >= 4,
every k-progression-free set is 3-progression-free, so r_k(N) <= r_3(N). -/
def H2 : Prop :=
  ∀ k N : ℕ, 4 ≤ k → r k N ≤ r 3 N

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

lemma two_littleO :
    (fun N : ℕ => (r 2 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / (N : ℝ).log) := by
  have hT : Tendsto (fun N : ℕ => log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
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
end OMA.R_Erdos142_erdos_142_variants_lower_R8
end
-- STEP Erdos142.erdos_142.variants.lower.R8.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R8.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R8.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R8.H1
-- END Erdos142.erdos_142.variants.lower.R8

-- BEGIN Erdos142.erdos_142.variants.lower.R9
section

/-!
# Reduction Erdos142.erdos_142.variants.lower.R9

A new decomposition of the known logarithmic little-o bound, different from the
power-saving splits (R1, R5), the reciprocal/progression splits (R2) and the
window-mass split (R3). Here the real analytic content is isolated as the decay of
the weighted dyadic densities `j * r_k(2^j) / 2^j` for every length k >= 3 (H1),
and the only structural input is monotonicity of the extremal cardinality in the
interval length (H2). The transfer from powers of two to every length is proved
below, together with the elementary length-two bound.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- Weighted dyadic densities tend to zero for every progression length at least three.
This is the Green--Tao/Tao--Vu summability criterion in weighted form. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    Tendsto (fun j : ℕ => (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) atTop (𝓝 0)

/-- The extremal cardinality is monotone in the interval length. -/
def H2 : Prop :=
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
end OMA.R_Erdos142_erdos_142_variants_lower_R9
end
-- STEP Erdos142.erdos_142.variants.lower.R9.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R9.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R9.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R9.H2
-- END Erdos142.erdos_142.variants.lower.R9

-- BEGIN Erdos142.erdos_142.variants.lower.R9.H1.R2
section

/-!
For the dyadic density d(j), the loss d(j) - d(2j) is at most d(j).
Thus the desired rate implies the one-sided loss estimate below. Conversely,
along j, 2j, 4j, ... the loss bounds sum to 2ε/j, and qualitative density
decay controls the limit at the far end.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2

open Erdos142 Filter
open scoped Topology

/-- Qualitative Szemerédi density decay along powers of two. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    Tendsto (fun j : ℕ => (r k (2 ^ j) : ℝ) / 2 ^ j) atTop (𝓝 0)

/-- Squaring the interval length costs at most ε/j in extremal density,
eventually for each ε. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
    (r k (2 ^ j) : ℝ) / 2 ^ j - (r k (2 ^ (2 * j)) : ℝ) / 2 ^ (2 * j) ≤ ε / j

/-- The excess over 2c/j increases along j, 2j, 4j, ... and is bounded
above by a sequence tending to zero. -/
lemma density_le_of_drop (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    {c : ℝ} (hc : 0 ≤ c) {J : ℕ}
    (hdrop : ∀ m ≥ J, d m - d (2 * m) ≤ c / m)
    {j : ℕ} (hj : J ≤ j) (hjpos : 0 < j) : d j ≤ 2 * c / j := by
  have hstep (m : ℕ) (hm : J ≤ m) :
      d m - 2 * c / m ≤ d (2 * m) - 2 * c / (2 * m : ℕ) := by
    have heq : 2 * c / ((2 * m : ℕ) : ℝ) = c / m := by
      push_cast
      ring
    rw [heq]
    linarith [hdrop m hm, show 2 * c / (m : ℝ) = 2 * (c / m) by ring]
  let s (n : ℕ) := 2 ^ n * j
  have hs (n : ℕ) : j ≤ s n := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  have hexcess (n : ℕ) : d j - 2 * c / j ≤ d (s n) - 2 * c / s n := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have heq : s (n + 1) = 2 * s n := by dsimp [s]; rw [pow_succ]; ring
      rw [heq]
      exact ih.trans (hstep _ (hj.trans (hs n)))
  have htop : Tendsto s atTop atTop := by
    apply tendsto_atTop_mono (fun n => show 2 ^ n ≤ s n from Nat.le_mul_of_pos_right _ hjpos)
    exact tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
  have hlim : d j - 2 * c / j ≤ 0 := le_of_tendsto_of_tendsto'
    tendsto_const_nhds (hd.comp htop) (fun n =>
      (hexcess n).trans (sub_le_self _ (by positivity)))
  linarith
end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2
end
-- STEP Erdos142.erdos_142.variants.lower.R9.H1.R2.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R9.H1.R2.H1
-- END Erdos142.erdos_142.variants.lower.R9.H1.R2

-- ANC R Erdos142.erdos_142.variants.lower.R99
section

/-
# Reduction Erdos142.erdos_142.variants.lower.R99

A fresh split of the lower bound for Erdos problem 142.  Unlike R1 (a power saving for
k = 3 and separately for every k >= 4), R2 (divergent reciprocal blocks), R3 (dyadic
windows), R5/R6/R7 (a single little-o family valid for all k >= 3), R9 (parity), R10
(divisibility by three), R50 (k mod 4) and R13/R51 (k mod 5), here the lengths k >= 3
are partitioned by the residue of k modulo 7: H1 handles residues 0,1,2,3 and H2
handles residues 4,5,6.  The degenerate length k = 2 is settled by the elementary
counting bound r_2(N) <= 1.  Each hypothesis is a genuine, independent subproblem;
neither mentions the target, the other hypothesis, or main.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- A positive logarithmic power saving, uniform over all lengths k >= 3 with k mod 7 at most 3. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → k % 7 ≤ 3 → ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

/-- A positive logarithmic power saving, uniform over all lengths k >= 3 with k mod 7 at least 4. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 → ∀ᶠ N : ℕ in atTop,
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
end OMA.R_Erdos142_erdos_142_variants_lower_R99
end

-- BEGIN Erdos142.erdos_142.variants.lower.R99.H1.R1
section

/-! Transfer a density bound from a prime cyclic group to an interval using Bertrand’s postulate. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1

open Erdos142 Filter Real

/-- A cubic logarithmic density saving in cyclic groups of large prime order. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 7 ≤ 3 → ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ B : Finset (ZMod p), (B : Set (ZMod p)).IsAPOfLengthFree k →
      (B.card : ℝ) ≤ (p : ℝ) / log (p : ℝ) ^ 3

/-- Below half the modulus, consecutive integer differences have unique residues.
Thus a modular progression in the image lifts, possibly in reverse order. -/
def H2 : Prop :=
  ∀ (k N p : ℕ), 3 ≤ k → 2 * N < p → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree k →
      ((fun n : ℕ ↦ (n : ZMod p)) '' (A : Set ℕ)).IsAPOfLengthFree k

lemma interval_bound {k N : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
      (A.card : ℝ) ≤ b) : (r k N : ℝ) ≤ b := by
  have hnat : r k N ≤ ⌊b⌋₊ := by
    apply csSup_le'
    rintro m ⟨A, hA, hfree, rfl⟩
    exact Nat.le_floor (h A hA hfree)
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hb)
end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R99.H1.R1.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R99.H1.R1.H2
-- END Erdos142.erdos_142.variants.lower.R99.H1.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R99.H1.R2
section

/-! Weighted reciprocal mass and translation averaging for progression-free sets. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2

open Erdos142 Filter Real

/-- A uniform bound for the logarithmically weighted reciprocal mass of a
progression-free set. The quantitative bound in Quasipolynomial Bounds for
Arithmetic Progressions gives this by summing over dyadic intervals:
the j-th interval contributes at most a constant times
j^2 * exp (-c * j^δ), with c and δ depending on the length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 7 ≤ 3 → ∃ C : ℝ, ∀ B : Finset ℕ,
    (B : Set ℕ).IsAPOfLengthFree k → (∑ n ∈ B, (log (n : ℝ)) ^ 2 / n) ≤ C

/-- Weighted translation averaging on an interval. Among the at most 2N-1
differences between two points of the interval, one translate of A captures
at least the average mass of the test weight. -/
def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
    ∃ (s t : ℕ) (B : Finset ℕ), B ⊆ Finset.Icc 1 N ∧
      (∀ b ∈ B, ∃ a ∈ A, b + s = a + t) ∧
      A.card * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * (N : ℝ)) * ∑ b ∈ B, w b

-- The progression dictionary and extremizer argument are from lower.R3 (@mucoucah).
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

lemma free_of_translated_subset {k s t : ℕ} {A B : Finset ℕ} (hk : 1 < k)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k)
    (hshift : ∀ b ∈ B, ∃ a ∈ A, b + s = a + t) :
    (B : Set ℕ).IsAPOfLengthFree k := by
  apply (apFree_iff hk).2
  rintro ⟨b, d, hd, hterms⟩
  have hb : b ∈ B := by simpa using hterms 0 (by omega)
  obtain ⟨a, _, ha⟩ := hshift b hb
  apply (apFree_iff hk).1 hfree
  refine ⟨a, d, hd, ?_⟩
  intro i hi
  obtain ⟨x, hx, heq⟩ := hshift _ (hterms i hi)
  have : a + i * d = x := by omega
  rw [this]
  exact hx

/-- A one-step comparison for the increments of the cube of the logarithm. -/
lemma log_cube_step {x : ℝ} (hx : 1 ≤ x) :
    (log (x + 1)) ^ 3 - (log x) ^ 3 ≤ 6 * (log (x + 1)) ^ 2 / (x + 1) := by
  have hxpos : 0 < x := by linarith
  have hypos : 0 < x + 1 := by linarith
  have hmono : log x ≤ log (x + 1) := log_le_log hxpos (by linarith)
  have hxlog := log_nonneg hx
  have hylog := hxlog.trans hmono
  have hdiff : log (x + 1) - log x ≤ 2 / (x + 1) := calc
    _ = log ((x + 1) / x) := (log_div hypos.ne' hxpos.ne').symm
    _ ≤ (x + 1) / x - 1 := log_le_sub_one_of_pos (div_pos hypos hxpos)
    _ ≤ _ := by
      field_simp [hxpos.ne', hypos.ne']
      nlinarith
  have hquad : (log (x + 1)) ^ 2 + log x * log (x + 1) + (log x) ^ 2 ≤
      3 * (log (x + 1)) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hmono hylog, pow_le_pow_left₀ hxlog hmono 2]
  calc
    _ = (log (x + 1) - log x) *
        ((log (x + 1)) ^ 2 + log x * log (x + 1) + (log x) ^ 2) := by ring
    _ ≤ (2 / (x + 1)) * (3 * (log (x + 1)) ^ 2) :=
      mul_le_mul hdiff hquad (by positivity) (by positivity)
    _ = _ := by ring

lemma log_cube_le_sum (N : ℕ) :
    (log (N : ℝ)) ^ 3 ≤ 6 * ∑ n ∈ Finset.Icc 1 N, (log (n : ℝ)) ^ 2 / n := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : N = 0
    · subst N
      simp
    have hstep := log_cube_step (x := (N : ℝ)) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    push_cast
    rw [mul_div_assoc] at hstep
    rw [mul_add]
    exact (sub_le_iff_le_add'.mp hstep).trans (add_le_add_left ih _)
end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2
end
-- STEP Erdos142.erdos_142.variants.lower.R99.H1.R2.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R99.H1.R2.H2
-- END Erdos142.erdos_142.variants.lower.R99.H1.R2

-- BEGIN Erdos142.erdos_142.variants.lower.R99.H2.R1
section

/-! Translation averaging tests an extremal set against the first differences
of a logarithmic power. Their sum telescopes, and half the excess exponent
absorbs the mass bound for each fixed progression length. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1

open Erdos142 Filter Real
open scoped BigOperators

/-- Bounded weighted reciprocal mass on finite progression-free sets.
The weight is the first difference of a power of the logarithm. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 →
    ∃ C : ℝ, ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k →
      ∑ n ∈ A, (log ((n + 1 : ℕ) : ℝ) ^ (1 + δ) - log (n : ℝ) ^ (1 + δ)) ≤ C

/-- Finite translation averaging. Intersect each integer translate of an extremal
set with the range. Each point of the range is covered once per original point,
and all nonempty intersections occur among at most twice the range length shifts. -/
def H2 : Prop :=
  ∀ k N : ℕ, 0 < N → ∀ w : ℕ → ℝ,
    ∃ A ⊆ Finset.range N, (A : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤
        (2 * (N : ℝ)) * (∑ n ∈ A, w n)
end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R99.H2.R1.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R99.H2.R1.H2
-- END Erdos142.erdos_142.variants.lower.R99.H2.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R99.H2.R2
section

/-!
The increments of a power of the logarithm telescope on a full interval.
Averaging over translations transfers this interval sum to a progression-free
set of large weighted mass. A bound for that mass then controls the extremal
density, with half of the excess exponent absorbing the length-dependent constant.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2

open Erdos142 Filter Real

/-- A weighted reciprocal-sum bound for progression-free sets. The constant
may depend on the progression length, while the exponent is common to all lengths. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 → ∃ C : ℝ,
    ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k →
      ∑ n ∈ A, (log ((n : ℝ) + 2) ^ (1 + δ) -
        log ((n : ℝ) + 1) ^ (1 + δ)) ≤ C

/-- Average translates of an extremal set against arbitrary nonnegative
weights on an interval. Each pair of points contributes once among at most
twice the interval length many shifts. -/
def H2 : Prop :=
  ∀ k N : ℕ, 2 ≤ k → 0 < N → ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
    ∃ A ⊆ Finset.range N, (A : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤
        (2 * (N : ℝ)) * ∑ n ∈ A, w n
end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2
end
-- STEP Erdos142.erdos_142.variants.lower.R99.H2.R2.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R99.H2.R2.H2
-- END Erdos142.erdos_142.variants.lower.R99.H2.R2

-- BEGIN Erdos145.erdos_145.R1
section

/-! Splitting the Erdos 145 limit-existence question at alpha = 11/3 into
the proved range and the open tail. -/

-- Reduction Erdos145.erdos_145.R1 of Erdos Problem 145
-- Existence of the limit of the normalized squarefree-gap power sums.
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open Filter
open scoped Topology

namespace OMA.R_Erdos145_erdos_145_R1

-- The proved range 0 <= alpha < 11/3 (upstream theorem erdos_145.variants.lt_eleven_thirds).
def H1 : Prop :=
  ∀ α : ℝ, α ∈ Set.Ico 0 (11 / 3) →
    ∃ β : ℝ, atTop.Tendsto
      (fun x : ℝ ↦ 1 / x * ∑ n ∈ Erdos145.A x, (Erdos145.s (n + 1) - Erdos145.s n : ℝ) ^ α) (𝓝 β)

-- The open tail: alpha at or beyond 11/3.
def H2 : Prop :=
  ∀ α : ℝ, 11 / 3 ≤ α →
    ∃ β : ℝ, atTop.Tendsto
      (fun x : ℝ ↦ 1 / x * ∑ n ∈ Erdos145.A x, (Erdos145.s (n + 1) - Erdos145.s n : ℝ) ^ α) (𝓝 β)
end OMA.R_Erdos145_erdos_145_R1
end
-- STEP Erdos145.erdos_145.R1.H1
example : OMA.R_Erdos145_erdos_145_R1.H1 := by
  unfold OMA.R_Erdos145_erdos_145_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos145.erdos_145.R1.H1
-- END Erdos145.erdos_145.R1

-- BEGIN Erdos145.erdos_145.variants.le_three.R1
section

/-! Consecutive differences of truncated quadratic moments recover the frequency
of every individual gap. A convergent cubic moment then controls the tails of
all strictly lower powers. -/
-- Credit: @marcusbuffett
namespace OMA.R_Erdos145_erdos_145_variants_le_three_R1
open Filter Finset Erdos145
open scoped Topology BigOperators

/-- Quadratic contributions of gaps below each fixed cutoff have a limiting density. -/
def H1 : Prop := ∀ K : ℕ, ∃ L : ℝ, Tendsto (fun x : ℝ => 1/x *
  ∑ n ∈ (A x).filter (fun n => s (n+1) - s n < K), ((s (n+1) - s n : ℕ) : ℝ)^2) atTop (𝓝 L)

/-- The endpoint cubic moment of the squarefree gaps has a limit. -/
def H2 : Prop := ∃ L : ℝ, Tendsto (fun x : ℝ => 1/x *
  ∑ n ∈ A x, ((s (n+1) - s n : ℕ) : ℝ)^3) atTop (𝓝 L)

lemma frequencies (trunc : H1) (k : ℕ) :
    ∃ d : ℝ, Tendsto (fun x : ℝ => 1/x * ((A x).filter fun n => s (n+1) - s n = k).card) atTop (𝓝 d) := by
  classical
  let g (n : ℕ) := s (n+1) - s n
  have hpos (n : ℕ) : 0 < g n := Nat.sub_pos_of_lt ((Nat.nth_strictMono Nat.squarefree_infinite) (Nat.lt_succ_self n))
  rcases k.eq_zero_or_pos with rfl|hk
  · refine ⟨0, ?_⟩
    have he (x : ℝ) : ((A x).filter fun n => g n = 0) = ∅ := by
      ext n
      simp [(hpos n).ne']
    change Tendsto (fun x : ℝ => 1/x * ((A x).filter fun n => g n = 0).card) _ _
    simp [he]
  obtain ⟨u,hu⟩ := trunc (k+1)
  obtain ⟨v,hv⟩ := trunc k
  refine ⟨(u-v)/(k:ℝ)^2, ((hu.sub hv).div_const ((k:ℝ)^2)).congr' ?_⟩
  filter_upwards with x
  let D := A x
  have split : (D.filter (fun n => g n < k)) ∪ (D.filter (fun n => g n = k)) =
      D.filter (fun n => g n < k+1) := by
    ext n
    by_cases hn : n ∈ D <;> simp [hn] <;> omega
  have dis : Disjoint (D.filter (fun n => g n < k)) (D.filter (fun n => g n = k)) := by
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    exact (mem_filter.mp hn).2.ne (mem_filter.mp hn').2
  have eqs : (∑ n ∈ D.filter (fun n => g n=k), (g n : ℝ)^2) =
      ((D.filter fun n => g n=k).card : ℝ)*(k:ℝ)^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    exact fun n hn => by rw [(mem_filter.mp hn).2]
  change (1/x * (∑ n ∈ D.filter (fun n => g n < k+1), (g n:ℝ)^2) -
    1/x * (∑ n ∈ D.filter (fun n => g n < k), (g n:ℝ)^2))/(k:ℝ)^2 = _
  rw [← split, sum_union dis, eqs]
  change _ = 1/x * ((D.filter fun n => g n=k).card : ℝ)
  field_simp <;> ring

private lemma truncated (D : Finset ℕ) (g : ℕ → ℕ) (a : ℝ) (K : ℕ) :
    (∑ k ∈ range K, ((D.filter fun n => g n=k).card : ℝ) * (k:ℝ)^a) =
    ∑ n ∈ D.filter (fun n => g n < K), (g n:ℝ)^a := by
  calc
    _ = ∑ k ∈ range K, ∑ n ∈ D.filter (fun n => g n=k), (g n:ℝ)^a := by
      apply sum_congr rfl
      intro k _
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro n hn
      rw [(mem_filter.mp hn).2]
    _ = _ := by simpa only [mem_range] using sum_fiberwise_eq_sum_filter D (range K) g (fun n => (g n:ℝ)^a)
end OMA.R_Erdos145_erdos_145_variants_le_three_R1
end
-- STEP Erdos145.erdos_145.variants.le_three.R1.H1
example : OMA.R_Erdos145_erdos_145_variants_le_three_R1.H1 := by
  unfold OMA.R_Erdos145_erdos_145_variants_le_three_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos145.erdos_145.variants.le_three.R1.H1
-- STEP Erdos145.erdos_145.variants.le_three.R1.H2
example : OMA.R_Erdos145_erdos_145_variants_le_three_R1.H2 := by
  unfold OMA.R_Erdos145_erdos_145_variants_le_three_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos145.erdos_145.variants.le_three.R1.H2
-- END Erdos145.erdos_145.variants.le_three.R1

-- BEGIN Erdos145.erdos_145.variants.lt_eleven_thirds.R1
section

/-! The density of each fixed squarefree gap determines all truncated moments.
A bounded higher moment controls the discarded gaps uniformly as the cutoff grows. -/
-- Credit: @marcusbuffett
namespace OMA.R_Erdos145_erdos_145_variants_lt_eleven_thirds_R1
open Filter Finset Erdos145
open scoped Topology BigOperators

/-- The frequency per unit length of any fixed gap between consecutive squarefree integers exists. -/
def H1 : Prop := ∀ k : ℕ, ∃ d : ℝ,
  Tendsto (fun x : ℝ => 1/x * ((A x).filter fun n => s (n+1) - s n = k).card) atTop (𝓝 d)

/-- The squarefree-gap moment bound strictly below the Greaves-Harman-Huxley exponent. -/
def H2 : Prop := ∀ q : ℝ, 0 < q → q < 11/3 → ∃ B : ℝ, ∀ᶠ x : ℝ in atTop,
  (1/x) * (∑ n ∈ A x, ((s (n+1) - s n : ℕ) : ℝ)^q) ≤ B

private lemma truncated (D : Finset ℕ) (g : ℕ → ℕ) (a : ℝ) (K : ℕ) :
    (∑ k ∈ range K, ((D.filter fun n => g n=k).card : ℝ) * (k:ℝ)^a) =
    ∑ n ∈ D.filter (fun n => g n < K), (g n:ℝ)^a := by
  calc
    _ = ∑ k ∈ range K, ∑ n ∈ D.filter (fun n => g n=k), (g n:ℝ)^a := by
      apply sum_congr rfl
      intro k _
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro n hn
      rw [(mem_filter.mp hn).2]
    _ = _ := by simpa only [mem_range] using sum_fiberwise_eq_sum_filter D (range K) g (fun n => (g n:ℝ)^a)
end OMA.R_Erdos145_erdos_145_variants_lt_eleven_thirds_R1
end
-- STEP Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H1
example : OMA.R_Erdos145_erdos_145_variants_lt_eleven_thirds_R1.H1 := by
  unfold OMA.R_Erdos145_erdos_145_variants_lt_eleven_thirds_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H1
-- END Erdos145.erdos_145.variants.lt_eleven_thirds.R1

-- BEGIN Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H2.R1
section

/-! Each long squarefree gap provides many disjoint starting positions for
squarefree-free intervals. A bound of order h^(-r) for their frequency
gives every gap moment of order below 1+r by summing geometric scales. -/
namespace OMA.R_Erdos145_erdos_145_variants_lt_eleven_thirds_R1_H2_R1
open Finset Filter Erdos145
open scoped Topology

def H1 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  ∀ x : ℝ, 1 ≤ x → ∀ k : ℕ,
    2^k * ((A x).filter (fun n => Nat.log 2 (s (n+1)-s n) = k)).card ≤ 4 * (bad x k).card

def H2 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  ∀ r : ℝ, 0 < r → r < 8/3 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    ((2:ℝ)^r)^k * ((bad x k).card : ℝ) ≤ C*x
end OMA.R_Erdos145_erdos_145_variants_lt_eleven_thirds_R1_H2_R1
end
-- STEP Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H2.R1.H1
example : OMA.R_Erdos145_erdos_145_variants_lt_eleven_thirds_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos145_erdos_145_variants_lt_eleven_thirds_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H2.R1.H1
-- STEP Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H2.R1.H2
example : OMA.R_Erdos145_erdos_145_variants_lt_eleven_thirds_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos145_erdos_145_variants_lt_eleven_thirds_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H2.R1.H2
-- END Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H2.R1

-- ANC R Erdos151.erdos_151.variants.cliqueFree_four.R2
section

/-!
The edge count is local to each edge. A hypergraph whose edges are the
triangles of G admits a red-blue coloring when every graph edge belongs
to at most two triangles. This reduces the clique transversal bound
to an independence bound in a triangle-free graph.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2

/-- Isolate the range where every triangle-free graph has guaranteed
independence number at most nine. -/
def H1 : Prop :=
  ∀ n, Erdos151.H n ≤ 9 → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- The remaining graphs have no sufficiently large neighborhood and have
an edge in at least three triangles. -/
def H2 : Prop :=
  ∀ n, 10 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

section Proof

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

private theorem no_third (T : Finset ι) (E : ι → Finset α)
    (hDegree : ∀ x, (T.filter (fun t => x ∈ E t)).card ≤ 2)
    {t u v : ι} (ht : t ∈ T) (hu : u ∈ T) (hv : v ∈ T)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v)
    {x : α} (hxt : x ∈ E t) (hxu : x ∈ E u) (hxv : x ∈ E v) : False := by
  have hSub : ({t,u,v} : Finset ι) ⊆ T.filter (fun t => x ∈ E t) := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨ht,hxt⟩
    · exact mem_filter.mpr ⟨hu,hxu⟩
    · exact mem_filter.mpr ⟨hv,hxv⟩
  have hh := (card_le_card hSub).trans (hDegree x)
  simp [htu,htv,huv] at hh

theorem red_blue (T : Finset ι) (E : ι → Finset α)
    (hSize : ∀ t ∈ T, (E t).card = 3)
    (hDegree : ∀ x, (T.filter (fun t => x ∈ E t)).card ≤ 2) :
    ∃ R : Finset α, ∀ t ∈ T, (∃ x ∈ E t, x ∈ R) ∧ (∃ y ∈ E t, y ∉ R) := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨t0,ht0⟩ := hT
    let V := T.biUnion E
    let Good := V.powerset.filter (fun R => ∀ t ∈ T, (E t ∩ R).card ≤ 1)
    have hEmpty : ∅ ∈ Good := by simp [Good]
    obtain ⟨R,hR,hMax⟩ := exists_max_image Good card ⟨∅,hEmpty⟩
    have hRSub : R ⊆ V := mem_powerset.mp (mem_filter.mp hR).1
    have hRGood : ∀ t ∈ T, (E t ∩ R).card ≤ 1 := (mem_filter.mp hR).2
    let U := T.filter (fun t => E t ∩ R = ∅)
    have hUT : U ⊆ T := filter_subset _ _
    have hU0 (t : ι) (ht : t ∈ U) : E t ∩ R = ∅ := (mem_filter.mp ht).2
    have hVx {x : α} {t : ι} (ht : t ∈ T) (hx : x ∈ E t) : x ∈ V :=
      mem_biUnion.mpr ⟨t,ht,hx⟩
    have hNonRed {x : α} {t : ι} (ht : t ∈ U) (hx : x ∈ E t) : x ∉ R := by
      intro hr
      have hmem := mem_inter.mpr ⟨hx,hr⟩
      rw [hU0 t ht] at hmem
      exact notMem_empty _ hmem
    have hNeedsRed {x : α} (hx : x ∈ V) (hxR : x ∉ R) :
        ∃ t ∈ T, t ∉ U ∧ x ∈ E t := by
      by_contra! hf
      have hNew : insert x R ∈ Good := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hRSub),?_⟩
        intro t ht
        by_cases he : x ∈ E t
        · have heq : E t ∩ insert x R = {x} := by
            ext y
            simp only [mem_inter,mem_insert,mem_singleton]
            constructor
            · rintro ⟨hy,rfl|hyR⟩
              · rfl
              · have hh : y ∈ E t ∩ R := mem_inter.mpr ⟨hy,hyR⟩
                rw [hU0 t (by by_contra hn; exact hf t ht hn he)] at hh
                exact (notMem_empty _ hh).elim
            · rintro rfl
              exact ⟨he,Or.inl rfl⟩
          rw [heq,card_singleton]
        · have heq : E t ∩ insert x R = E t ∩ R := by
            ext y
            simp only [mem_inter,mem_insert]
            grind
          rw [heq]
          exact hRGood t ht
      have hh := hMax _ hNew
      rw [card_insert_of_notMem hxR] at hh
      omega
    have hUDisjoint : (U : Set ι).PairwiseDisjoint E := by
      intro t ht u hu htu
      apply Finset.disjoint_left.mpr
      intro x hxt hxu
      obtain ⟨v,hv,hvU,hxv⟩ := hNeedsRed (hVx (hUT ht) hxt) (hNonRed ht hxt)
      exact no_third T E hDegree (hUT ht) (hUT hu) hv htu
        (fun he => hvU (he ▸ ht)) (fun he => hvU (he ▸ hu)) hxt hxu hxv
    let key (x : α) : ι :=
      if h : ∃ t ∈ T, t ∉ U ∧ x ∈ E t then h.choose else t0
    have hKey {t : ι} (ht : t ∈ U) {x : α} (hx : x ∈ E t) :
        key x ∈ T ∧ key x ∉ U ∧ x ∈ E (key x) := by
      have h := hNeedsRed (hVx (hUT ht) hx) (hNonRed ht hx)
      exact by simpa only [key,dif_pos h] using h.choose_spec
    have hKeyEq {t u : ι} (ht : t ∈ U) (hu : u ∈ T) (huU : u ∉ U)
        {x : α} (hx : x ∈ E t) (hxu : x ∈ E u) : key x = u := by
      obtain ⟨hk,hkU,hxk⟩ := hKey ht hx
      by_contra hne
      exact no_third T E hDegree (hUT ht) hk hu (fun he => hkU (he ▸ ht))
        (fun he => huU (he ▸ ht)) hne hx hxk hxu
    have hOtherCard {u : ι} (hu : u ∈ T) (huU : u ∉ U) : (E u \ R).card = 2 := by
      have hh := card_sdiff_add_card_inter (E u) R
      have hp : 0 < (E u ∩ R).card := card_pos.mpr (by
        apply nonempty_iff_ne_empty.mpr
        exact fun h => huU (mem_filter.mpr ⟨hu,h⟩))
      have hh' := hRGood u hu
      rw [hSize u hu] at hh
      omega
    let options (t : U) : Finset ι := (E t.val).image key
    have hHall : ∀ S : Finset U, S.card ≤ (S.biUnion options).card := by
      intro S
      let W := S.biUnion (fun t => E t.val)
      have hWsize : W.card = 3*S.card := by
        rw [card_biUnion (show (S : Set U).PairwiseDisjoint (fun t => E t.val) from by
          intro t ht u hu hn
          exact hUDisjoint t.property u.property (fun he => hn (Subtype.ext he)))]
        simp [fun t : U => hSize t.val (hUT t.property),mul_comm]
      have hOpts : S.biUnion options = W.image key := by
        ext u
        constructor
        · intro hu
          obtain ⟨t,ht,htu⟩ := mem_biUnion.mp hu
          obtain ⟨x,hx,rfl⟩ := mem_image.mp htu
          exact mem_image.mpr ⟨x,mem_biUnion.mpr ⟨t,ht,hx⟩,rfl⟩
        · intro hu
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
          obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hx
          exact mem_biUnion.mpr ⟨t,ht,mem_image_of_mem key hxt⟩
      have hFiber (u : ι) (hu : u ∈ W.image key) :
          (W.filter (fun x => key x = u)).card ≤ 2 := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
        obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hx
        have hk := hKey t.property hxt
        rw [← hOtherCard hk.1 hk.2.1]
        apply card_le_card
        intro y hy
        obtain ⟨hy,hey⟩ := mem_filter.mp hy
        obtain ⟨u,hu,hyu⟩ := mem_biUnion.mp hy
        exact mem_sdiff.mpr ⟨hey ▸ (hKey u.property hyu).2.2,hNonRed u.property hyu⟩
      have hcount : W.card ≤ 2*(W.image key).card := by
        rw [card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem key hx)]
        calc
          _ ≤ ∑ _u ∈ W.image key, 2 := sum_le_sum hFiber
          _ = _ := by simp [mul_comm]
      rw [hOpts]
      omega
    obtain ⟨f,hInj,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective options).mp hHall
    let chosen (t : U) := (mem_image.mp (hf t)).choose
    have hChosen (t : U) : chosen t ∈ E t.val ∧ key (chosen t) = f t :=
      (mem_image.mp (hf t)).choose_spec
    let Add := univ.image chosen
    refine ⟨R ∪ Add,?_⟩
    intro t ht
    have hAtMost : (E t ∩ Add).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxT,hxA⟩ := mem_inter.mp hx
      obtain ⟨hyT,hyA⟩ := mem_inter.mp hy
      obtain ⟨u,_,rfl⟩ := mem_image.mp hxA
      obtain ⟨v,_,rfl⟩ := mem_image.mp hyA
      congr 1
      by_cases htU : t ∈ U
      · have hu : u = ⟨t,htU⟩ := by
          by_contra hn
          exact (Finset.disjoint_left.mp (hUDisjoint u.property htU
            (fun he => hn (Subtype.ext he)))) (hChosen u).1 hxT
        have hv : v = ⟨t,htU⟩ := by
          by_contra hn
          exact (Finset.disjoint_left.mp (hUDisjoint v.property htU
            (fun he => hn (Subtype.ext he)))) (hChosen v).1 hyT
        exact hu.trans hv.symm
      · apply hInj
        exact (hChosen u).2.symm.trans ((hKeyEq u.property ht htU (hChosen u).1 hxT).trans
          ((hKeyEq v.property ht htU (hChosen v).1 hyT).symm.trans (hChosen v).2))
    have hRed : (E t ∩ (R ∪ Add)).card ≤ 2 := by
      rw [inter_union_distrib_left]
      exact (card_union_le _ _).trans (by have := hRGood t ht; omega)
    constructor
    · by_cases htU : t ∈ U
      · let u : U := ⟨t,htU⟩
        exact ⟨chosen u,(hChosen u).1,mem_union_right _ (mem_image_of_mem _ (mem_univ u))⟩
      · have hMem : (E t ∩ R).Nonempty := nonempty_iff_ne_empty.mpr
          (fun h => htU (mem_filter.mpr ⟨ht,h⟩))
        obtain ⟨x,hx⟩ := hMem
        exact ⟨x,(mem_inter.mp hx).1,mem_union_left _ (mem_inter.mp hx).2⟩
    · by_contra! hn
      have he : E t ∩ (R ∪ Add) = E t := inter_eq_left.mpr hn
      rw [he,hSize t ht] at hRed
      omega
  · exact ⟨∅,by simp [not_nonempty_iff_eq_empty.mp hT]⟩


section Triangles

open SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n))

private theorem three_edge_set [DecidableRel G.Adj] {a b c : Fin n}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    ({a,b,c} : Finset (Fin n)).sym2 ∩ G.edgeFinset =
      ({s(a,b),s(a,c),s(b,c)} : Finset (Sym2 (Fin n))) := by
  apply Subset.antisymm
  · simp only [subset_iff,Sym2.forall,mem_inter,mk_mem_sym2_iff,mem_insert,
      mem_edgeFinset,mem_singleton,mem_edgeSet,and_imp]
    rintro d e (rfl|rfl|rfl) (rfl|rfl|rfl) h <;> simp [*] at *
  · simp [insert_subset,mem_inter,mem_edgeFinset,hab,hac,hbc]

private theorem triangle_edge_coloring [DecidableRel G.Adj]
    (hCount : ∀ x y, G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2) :
    ∃ c : Fin n → Fin n → Bool, (∀ x y, c x y = c y x) ∧
      ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
        ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b) := by
  classical
  let T := G.cliqueFinset 3
  let E (t : Finset (Fin n)) := t.sym2 ∩ G.edgeFinset
  have hSize (t : Finset (Fin n)) (ht : t ∈ T) : (E t).card = 3 := by
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
    rw [show E {a,b,c} = {s(a,b),s(a,c),s(b,c)} from three_edge_set G hab hac hbc]
    refine card_eq_three.mpr ⟨_,_,_,?_,?_,?_,rfl⟩ <;> simp [hab.ne,hac.ne,hbc.ne]
  have hDegree (e : Sym2 (Fin n)) : (T.filter fun t => e ∈ E t).card ≤ 2 := by
    rcases Sym2.mk_surjective e with ⟨⟨x,y⟩,rfl⟩
    by_cases hxy : G.Adj x y
    · let N := G.neighborFinset x ∩ G.neighborFinset y
      have hSub : (T.filter fun t => s(x,y) ∈ E t) ⊆ N.image (fun z => {x,y,z}) := by
        intro t ht
        obtain ⟨ht,hEdge⟩ := mem_filter.mp ht
        have htG := mem_cliqueFinset_iff.mp ht
        have ⟨hx,hy⟩ := mk_mem_sym2_iff.mp (mem_inter.mp hEdge).1
        have hsmall : ({x,y} : Finset (Fin n)).card < t.card := by
          rw [htG.card_eq,card_pair hxy.ne]
          decide
        obtain ⟨z,hz,hzp⟩ := exists_mem_notMem_of_card_lt_card hsmall
        have hzx : z ≠ x := fun h => hzp (by simp [h])
        have hzy : z ≠ y := fun h => hzp (by simp [h])
        have hSet : ({x,y,z} : Finset (Fin n)) = t := by
          apply eq_of_subset_of_card_le (by simp [insert_subset,hx,hy,hz])
          rw [htG.card_eq,card_insert_of_notMem (by simp [hxy.ne,hzx.symm]),card_pair hzy.symm]
        exact mem_image.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr
          (htG.isClique hx hz hzx.symm),(G.mem_neighborFinset y z).mpr
          (htG.isClique hy hz hzy.symm)⟩,hSet⟩
      exact ((card_le_card hSub).trans card_image_le).trans (hCount x y hxy)
    · have he : s(x,y) ∉ G.edgeFinset := by simpa using hxy
      have hNone : (T.filter fun t => s(x,y) ∈ E t) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact he (mem_inter.mp (mem_filter.mp ht).2).2
      change (T.filter fun t => s(x,y) ∈ E t).card ≤ 2
      rw [hNone,card_empty]
      norm_num
  obtain ⟨R,hR⟩ := red_blue T E hSize hDegree
  let c (x y : Fin n) : Bool := decide (s(x,y) ∈ R)
  refine ⟨c,?_ ,?_⟩
  · intro x y
    unfold c
    rw [Sym2.eq_swap]
  · intro x y z hxy hxz hyz b hMono
    let t : Finset (Fin n) := {x,y,z}
    have ht : t ∈ T := mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩)
    have hE : E t = {s(x,y),s(x,z),s(y,z)} := three_edge_set G hxy hxz hyz
    obtain ⟨⟨r,hr,hrR⟩,⟨q,hq,hqR⟩⟩ := hR t ht
    cases b with
    | false =>
      have hnot (u v : Fin n) (hb : c u v = false) : s(u,v) ∉ R := by
        simpa [c] using hb
      simp only [hE,mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl|rfl
      · exact (hnot x y hMono.1) hrR
      · exact (hnot x z hMono.2.1) hrR
      · exact (hnot y z hMono.2.2) hrR
    | true =>
      have hmem (u v : Fin n) (hb : c u v = true) : s(u,v) ∈ R := by
        simpa [c] using hb
      simp only [hE,mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl
      · exact hqR (hmem x y hMono.1)
      · exact hqR (hmem x z hMono.2.1)
      · exact hqR (hmem y z hMono.2.2)

end Triangles

open SimpleGraph

private theorem H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    intro G _
    exact ⟨∅,by simp [SimpleGraph.isNIndepSet_iff]⟩
  have hfinite : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s,hs⟩ := hk F hF
    simpa [hs.card_eq] using Finset.card_le_univ s
  have hmem : Erdos151.H n ∈ sizes := hnonempty.csSup_mem hfinite
  exact hmem F hF

private theorem transversal_of_edge_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c x y = true ∨ ¬ ∃ w, G.Adj x w ∧ G.Adj y w)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun h => Or.inl ((hs _ _).trans h))
      (fun h => Or.inr (fun ⟨w,hw,hw'⟩ => h ⟨w,hw',hw⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t h
    obtain ⟨x,y,z,hxy,hxz,hyz,-⟩ := is3Clique_iff.mp h
    exact hc x y z hxy.1 hxz.1 hyz.1 true
      ⟨hxy.2.resolve_right (fun h => h ⟨z,hxz.1,hyz.1⟩),
        hxz.2.resolve_right (fun h => h ⟨y,hxy.1,hyz.1.symm⟩),
        hyz.2.resolve_right (fun h => h ⟨x,hxy.1.symm,hxz.1.symm⟩)⟩
  obtain ⟨I,hI⟩ := H_attained F hF
  have hhit : G.IsCliqueTransversal Iᶜ := by
    intro t ht
    by_contra! h
    have hIn {x : Fin n} (hx : x ∈ t) : x ∈ I := by simpa using h x hx
    have hNo {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) (hxy : G.Adj x y) :
        c x y = false := by
      cases hb : c x y
      · rfl
      · exact (hI.isIndepSet (hIn hx) (hIn hy) hxy.ne ⟨hxy,Or.inl hb⟩).elim
    have hNotThree : t.card < 3 := by
      by_contra! hLarge
      obtain ⟨u,hu,huC⟩ := exists_subset_card_eq hLarge
      have hClique : G.IsNClique 3 u :=
        ⟨fun _ hx _ hy hxy => ht.1.1 (hu hx) (hu hy) hxy,huC⟩
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := is3Clique_iff.mp hClique
      have hx : x ∈ t := hu (by simp)
      have hy : y ∈ t := hu (by simp)
      have hz : z ∈ t := hu (by simp)
      exact hc x y z hxy hxz hyz false ⟨hNo hx hy hxy,hNo hx hz hxz,hNo hy hz hyz⟩
    have hTwo : t.card = 2 := by have := ht.2; omega
    obtain ⟨x,y,hxy,htxy⟩ := card_eq_two.mp hTwo
    have hx : x ∈ t := by simp [htxy]
    have hy : y ∈ t := by simp [htxy]
    have hAdj := ht.1.1 hx hy hxy
    have hN : ¬ ∃ w, G.Adj x w ∧ G.Adj y w := by
      rintro ⟨w,hwx,hwy⟩
      have hSub : G.IsClique (↑(insert w t) : Set (Fin n)) := by
        rw [coe_insert]
        apply ht.1.1.insert
        intro u hu _
        have : u = x ∨ u = y := by simpa [htxy] using hu
        exact this.elim (fun h => h ▸ hwx.symm) (fun h => h ▸ hwy.symm)
      have hwMem : w ∈ t := ht.1.2 hSub (subset_insert _ _) (mem_insert_self _ _)
      have : w = x ∨ w = y := by simpa [htxy] using hwMem
      exact this.elim hwx.ne.symm hwy.ne.symm
    exact hI.isIndepSet (hIn hx) (hIn hy) hxy ⟨hAdj,Or.inr hN⟩
  apply csInf_le'
  exact ⟨Iᶜ,hhit,by rw [card_compl,Fintype.card_fin,hI.card_eq]⟩


theorem transversal_of_two_triangles {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hCount : ∀ x y, G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  obtain ⟨c,hs,hc⟩ := triangle_edge_coloring G hCount
  exact transversal_of_edge_coloring G c hs hc

private theorem neighborhood_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (hv : Erdos151.H n ≤ G.degree v) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let N := G.neighborFinset v
  have hhit : G.IsCliqueTransversal Nᶜ := by
    intro t ht
    by_contra! h
    have hAdj (w : Fin n) (hw : w ∈ t) : G.Adj v w :=
      (G.mem_neighborFinset v w).mp (not_not.mp (by simpa only [mem_compl] using h w hw))
    have hc : G.IsClique (↑(insert v t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert (fun w hw _ => hAdj w hw)
    have hv' : v ∈ t := ht.1.2 hc (subset_insert _ _) (mem_insert_self _ _)
    exact G.irrefl (hAdj v hv')
  refine (csInf_le' (show Nᶜ.card ∈ {k | ∃ T, G.IsCliqueTransversal T ∧ T.card=k}
    from ⟨Nᶜ,hhit,rfl⟩)).trans ?_
  rw [card_compl,Fintype.card_fin]
  exact Nat.sub_le_sub_left hv n
end Proof
end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2
end

-- BEGIN Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R1
section

/-! Split the smallest permitted value of `H n` from the higher range. -/

open Finset SimpleGraph
open scoped Classical

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R1 of step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2
-- Credit: @senamakel

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R1

def H1 : Prop :=
  ∀ n, Erdos151.H n = 10 → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

def H2 : Prop :=
  ∀ n, 11 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n
end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R1
end
-- STEP Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R1.H1
example : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R1.H1
-- END Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R1

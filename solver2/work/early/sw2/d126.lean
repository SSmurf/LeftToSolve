import Mathlib
import FormalConjectures.ErdosProblems.«920»
import FormalConjectures.ErdosProblems.«929»
import FormalConjectures.ErdosProblems.«930»
import FormalConjectures.ErdosProblems.«932»
import FormalConjectures.ErdosProblems.«933»
import FormalConjectures.ErdosProblems.«934»
import FormalConjectures.ErdosProblems.«935»
import FormalConjectures.ErdosProblems.«936»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic
set_option maxHeartbeats 40000

-- BEGIN Erdos920.erdos_920.variants.lower_bound_k_ge_5.R1
section

/-! Bradač's Ramsey lower bound supplies an independent-set obstruction.
The passage from a graph to its chromatic number adapts the four-clique
argument of @hyprspacecoyote and @ivillar in this repository. -/
namespace OMA.R_Erdos920_erdos_920_variants_lower_bound_k_ge_5_R1
open Filter Asymptotics SimpleGraph

/-- Bradač's polynomial-over-polylogarithm lower bound for each fixed clique size. -/
def H1 : Prop := ∀ k : ℕ, 5≤k → ∃ a : ℕ, ∃ C : ℝ, 0<a ∧ 0<C ∧ ∀ᶠ m : ℕ in atTop,
  C*(m:ℝ)^(k-1)/(Real.log m)^a ≤ (SimpleGraph.classicalRamsey k m : ℝ)

/-- Numerical inversion, with no graphs in the statement. -/
def H2 : Prop := ∀ d : ℕ, 2≤d → ∀ a C : ℝ, 0<a → 0<C → ∀ R F : ℕ → ℕ,
  (∀ᶠ m : ℕ in atTop, C*(m:ℝ)^d/(Real.log m)^a ≤ (R m:ℝ)) →
  (∀ n m : ℕ, 0<n → n<R m → (n:ℝ)/m ≤ F n) →
  (fun n : ℕ => (n:ℝ)^(1-1/(d:ℝ))/(Real.log n)^(a/(d:ℝ))) =O[atTop] (fun n => (F n:ℝ))

lemma chi_le_f {k : ℕ} (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree k) :
    G.chromaticNumber ≤ (Erdos920.f k n : ℕ∞) := by
  have hle : G.chromaticNumber ≤ (n : ℕ∞) := by
    have := G.chromaticNumber_le_card
    simpa using this
  have hfin : G.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  obtain ⟨x, hx⟩ := ENat.ne_top_iff_exists.1 hfin
  have hbdd : BddAbove {x : ℕ | ∃ G : SimpleGraph (Fin n), ∃ (_ : G.CliqueFree k),
      G.chromaticNumber = ↑x} := by
    refine ⟨n, fun y ⟨H, _, hH⟩ => ?_⟩
    have := H.chromaticNumber_le_card
    rw [hH] at this
    simpa using this
  have hmem : x ∈ {x : ℕ | ∃ G : SimpleGraph (Fin n), ∃ (_ : G.CliqueFree k),
      G.chromaticNumber = ↑x} := ⟨G, hG, hx.symm⟩
  rw [← hx]
  exact_mod_cast le_csSup hbdd hmem

/-- `χ(G) ≥ n / α(G)` in real form. -/
lemma n_div_le_f {k : ℕ} (n : ℕ) (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree k)
    (m : ℕ) (hα : G.indepNum < m) : (n : ℝ) / m ≤ Erdos920.f k n := by
  have hα1 : 1 ≤ G.indepNum := by
    have : ({⟨0, by omega⟩} : Finset (Fin n)).card ≤ G.indepNum := by
      apply IsIndepSet.card_le_indepNum
      intro u hu v hv huv
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
      exact absurd (hu.trans hv.symm) huv
    simpa using this
  have h1 := G.card_div_indepNum_le_chromaticNumber
  have h2 := h1.trans (chi_le_f n G hG)
  have h3 : ⌈((Nat.card (Fin n) : ℚ≥0) / (G.indepNum : ℚ≥0))⌉₊ ≤ Erdos920.f k n := by
    exact_mod_cast h2
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h3
  have h4 : ((n : ℚ≥0) / (G.indepNum : ℚ≥0)) ≤ Erdos920.f k n :=
    (Nat.le_ceil _).trans (by exact_mod_cast h3)
  have h5 : (n : ℝ) / G.indepNum ≤ Erdos920.f k n := by
    have := (NNRat.cast_le (K := ℝ)).2 h4
    push_cast at this
    exact this
  have hmR : (G.indepNum : ℝ) ≤ m := by exact_mod_cast hα.le
  have hαpos : (0 : ℝ) < G.indepNum := by exact_mod_cast hα1
  refine le_trans ?_ h5
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hαpos hmR


lemma witness (k m N : ℕ) (hN : N<SimpleGraph.classicalRamsey k m) : ∃ G : SimpleGraph (Fin N), G.CliqueFree k ∧ G.indepNum < m := by
  unfold SimpleGraph.classicalRamsey SimpleGraph.graphRamsey at hN
  have hnot := Nat.notMem_of_lt_sInf hN
  simp only [Set.mem_setOf_eq, not_forall, not_or] at hnot
  obtain ⟨C, h4, hm⟩ := hnot
  refine ⟨C, ?_, ?_⟩
  · by_contra h
    exact h4 ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mp h)
  · by_contra h
    rw [not_lt] at h
    have hfree : Cᶜ.CliqueFree m := by
      by_contra h'
      exact hm ((SimpleGraph.not_cliqueFree_iff_top_isContained m).mp h')
    have hfree' : Cᶜ.CliqueFree Cᶜ.cliqueNum := by
      apply hfree.mono
      rw [SimpleGraph.cliqueNum_compl]
      exact h
    obtain ⟨s, hs⟩ := Cᶜ.exists_isNClique_cliqueNum
    exact hfree' s hs
end OMA.R_Erdos920_erdos_920_variants_lower_bound_k_ge_5_R1
end
-- STEP Erdos920.erdos_920.variants.lower_bound_k_ge_5.R1.H1
example : OMA.R_Erdos920_erdos_920_variants_lower_bound_k_ge_5_R1.H1 := by
  unfold OMA.R_Erdos920_erdos_920_variants_lower_bound_k_ge_5_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos920.erdos_920.variants.lower_bound_k_ge_5.R1.H1
-- STEP Erdos920.erdos_920.variants.lower_bound_k_ge_5.R1.H2
example : OMA.R_Erdos920_erdos_920_variants_lower_bound_k_ge_5_R1.H2 := by
  unfold OMA.R_Erdos920_erdos_920_variants_lower_bound_k_ge_5_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos920.erdos_920.variants.lower_bound_k_ge_5.R1.H2
-- END Erdos920.erdos_920.variants.lower_bound_k_ge_5.R1

-- BEGIN Erdos929.erdos_929.variants.rosser.R1
section

/-! # From Jacobsthal's interval estimate to the least covering prime

At the least admissible prime bound a covered block actually exists. We use
factorial periodicity to pass from density to a finite block. Chebyshev's
explicit estimate then converts a bound in terms of the number of prime
divisors into a square-root lower bound for the size of the largest prime. -/

namespace OMA.R_Erdos929_erdos_929_variants_rosser_R1
open Finset Filter Erdos929

-- Iwaniec's bound for a block covered by r distinct primes.
def H1 : Prop := ∃ C : ℝ, 0<C ∧ ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
  ∀ k n : ℕ, (∀ i ∈ Icc 1 k, ∃ p ∈ P, p ∣ n+i) →
    (k:ℝ) ≤ C*((P.card:ℝ)*Real.log ((P.card:ℝ)+1))^2

-- A periodic set of natural numbers has positive density exactly when nonempty.
def H2 : Prop := ∀ (T : Set ℕ) (m : ℕ), 0 < m →
  (∀ n : ℕ, n+m∈T ↔ n∈T) → (T.HasPosDensity ↔ T.Nonempty)

lemma factor_period (x k n : ℕ) :
    AllHaveSmallPrimeFactor x k (n+x.factorial) ↔ AllHaveSmallPrimeFactor x k n := by
  have shift (p i : ℕ) (pr : p.Prime) (px : p≤x) :
      p ∣ n+x.factorial+i ↔ p ∣ n+i := by
    rw [Nat.add_right_comm]
    exact (Nat.dvd_add_iff_left (Nat.dvd_factorial pr.pos px)).symm
  constructor <;> intro h i hi <;> obtain ⟨p,pr,px,dvd⟩ := h i hi
  · exact ⟨p,pr,px,(shift p i pr px).mp dvd⟩
  · exact ⟨p,pr,px,(shift p i pr px).mpr dvd⟩

lemma least_witness (periodic : H2) (k : ℕ) : ∃ n, AllHaveSmallPrimeFactor (S k) k n := by
  have equiv (x:ℕ) := periodic {n | AllHaveSmallPrimeFactor x k n} x.factorial
    (Nat.factorial_pos _) (factor_period x k)
  have first : AllHaveSmallPrimeFactor (k+1) k 1 := by
    intro i hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd (show 1+i≠1 by omega)
    exact ⟨p,pr,by have := Nat.le_of_dvd (show 0<1+i by omega) dv; omega,dv⟩
  let choices := {x : ℕ | {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity}
  have nonempty : choices.Nonempty := ⟨k+1,(equiv _).mpr ⟨1,first⟩⟩
  exact (equiv _).mp (Nat.sInf_mem nonempty)

-- π(x) log(π(x)+1) is bounded by a constant times x, with an explicit constant.
lemma prime_count_log (x:ℕ) (hx : 2≤x) :
    ((Nat.primesLE x).card:ℝ)*Real.log (((Nat.primesLE x).card:ℝ)+1)
      ≤ (4*Real.log 4+4)*x := by
  let r := (Nat.primesLE x).card
  have hr : r ≤ x+1 := by
    dsimp [r]
    rw [Nat.primesLE_eq_filter_range]
    simpa using card_le_card (filter_subset Nat.Prime (range (x+1)))
  have x2 : (2:ℝ)≤x := by exact_mod_cast hx
  have xp : 0<(x:ℝ) := by linarith
  have lp := Real.log_pos (show 1<(x:ℝ) by linarith)
  have le : (r:ℝ)+1 ≤ (x:ℝ)^2 := by
    have hr' : (r:ℝ) ≤ (x:ℝ)+1 := by exact_mod_cast hr
    nlinarith [mul_nonneg (sub_nonneg.mpr x2) (show 0≤(x:ℝ)+1 by positivity)]
  have logs : Real.log ((r:ℝ)+1) ≤ 2*Real.log (x:ℝ) := by
    have h := Real.log_le_log (show 0<(r:ℝ)+1 by positivity) le
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have small : Real.sqrt (x:ℝ) * Real.log x ≤ 2*x := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr xp)
    rw [Real.log_sqrt xp.le] at h
    nlinarith [mul_nonneg (Real.sqrt_nonneg (x:ℝ))
      (show 0≤2*Real.sqrt (x:ℝ)-Real.log x by linarith),Real.sq_sqrt xp.le]
  have est := Chebyshev.pi_le_log4_mul_div (x:=(x:ℝ)) (by linarith)
  rw [Nat.floor_natCast,Real.log_sqrt xp.le,←Nat.primesLE_card_eq_primeCounting] at est
  change (r:ℝ) ≤ _ at est
  have prod : (r:ℝ)*Real.log x ≤ (2*Real.log 4+2)*x := by
    have h : (r:ℝ)-Real.sqrt x ≤ Real.log 4*x/(Real.log x/2) := by linarith
    have hh := (le_div_iff₀ (show 0<Real.log x/2 by linarith)).mp h
    nlinarith
  change (r:ℝ)*_ ≤ _
  nlinarith [mul_le_mul_of_nonneg_left logs (show 0≤(r:ℝ) by positivity)]
end OMA.R_Erdos929_erdos_929_variants_rosser_R1
end
-- STEP Erdos929.erdos_929.variants.rosser.R1.H2
example : OMA.R_Erdos929_erdos_929_variants_rosser_R1.H2 := by
  unfold OMA.R_Erdos929_erdos_929_variants_rosser_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos929.erdos_929.variants.rosser.R1.H2
-- END Erdos929.erdos_929.variants.rosser.R1

-- BEGIN Erdos930.erdos_930.R1
section

-- Reduction Erdos930.erdos_930.R1 of Erdős Problem 930
-- Credit: @sntntHb
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Sketch: split by the number r of intervals.
--   H1: the Erdős–Selfridge theorem (1975): a product of k ≥ 2 consecutive positive integers is
--       never a perfect power. This is stated exactly as upstream variants.consecutive_integers.
--       main derives the case r = 1 from it with k = 2: the single interval Icc a b with
--       1 ≤ a and a + 1 ≤ b is Icc (n + 1) (n + j) for n = a - 1 and j = b - a + 1 ≥ 2.
--   H2: every r ≥ 2. This is the open part (for r = 2 the intervals must be long, see Erdős 363).
-- main: case split on r = 1 or r ≥ 2. No computer search was used.

namespace OMA.R_Erdos930_erdos_930_R1

open Erdos930 Finset

def H1 : Prop :=
  ∀ n k : ℕ, 0 ≤ n → 2 ≤ k → ¬ IsPower (∏ m ∈ Icc (n + 1) (n + k), m)

def H2 : Prop :=
  ∀ r ≥ 2, ∃ k, ∀ I₁ I₂ : Fin r → ℕ,
    (∀ i : Fin r, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      (∀ i j : Fin r, i < j → I₂ i < I₁ j) →
        ¬ IsPower (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m)
end OMA.R_Erdos930_erdos_930_R1
end
-- STEP Erdos930.erdos_930.R1.H1
example : OMA.R_Erdos930_erdos_930_R1.H1 := by
  unfold OMA.R_Erdos930_erdos_930_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos930.erdos_930.R1.H1
-- END Erdos930.erdos_930.R1

-- BEGIN Erdos932.erdos_932.R1
section

-- Reduction Erdos932.erdos_932.R1 of Erdős Problem 932
-- Credit: @Oceanswave

/-!
# Elementary Prime-Divisor & Pair-Extraction Reduction of Erdős Problem 932

Reduces Erdős Problem 932 (infinitely many prime gaps `(p_r, p_{r+1})` containing at least two
integers `m` with `m.maxPrimeFac < p_{r+1} - p_r`) into two exact, lossless components:
1. `H1`: **Max-Prime-Factor & Cardinality-2 Unfolding Bridge** — proves for `m > 1` that
   `(∀ q, q.Prime → q ∣ m → q < g) → m.maxPrimeFac < g`, converts ordered pairs `p_r < m1 < m2 < p_{r+1}`
   into `2 ≤ (Finset.Ioo p_r p_{r+1} |>.filter ...).card`, and converts unbounded existence
   `∀ N, ∃ r ≥ N` into `Set.Infinite`.
2. `H2`: **Elementary Smooth-Pair Prime-Gap Core** — for every `N`, there exist `r ≥ N` and
   integers `p_r < m1 < m2 < p_{r+1}` whose every prime divisor is strictly smaller than `p_{r+1} - p_r`.
-/

namespace OMA.R_Erdos932_erdos_932_R1

open scoped Classical

/-- Max-prime-factor and cardinality-2 unfolding bridge: unboundedly many prime-gap intervals
`(p_r, p_{r+1})` containing two distinct `(p_{r+1} - p_r)`-smooth integers imply
`Erdos932.erdos_932`. -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
    ∃ m1 m2 : ℕ,
      r.nth Nat.Prime < m1 ∧ m1 < m2 ∧ m2 < r.succ.nth Nat.Prime ∧
      (∀ q : ℕ, q.Prime → q ∣ m1 → q < r.succ.nth Nat.Prime - r.nth Nat.Prime) ∧
      (∀ q : ℕ, q.Prime → q ∣ m2 → q < r.succ.nth Nat.Prime - r.nth Nat.Prime)) →
  { r : ℕ | 2 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
    (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card }.Infinite

/-- Elementary smooth-pair prime-gap core: for every `N : ℕ`, there exist `r ≥ N` and integers
`p_r < m1 < m2 < p_{r+1}` all of whose prime divisors are strictly less than `p_{r+1} - p_r`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
    ∃ m1 m2 : ℕ,
      r.nth Nat.Prime < m1 ∧ m1 < m2 ∧ m2 < r.succ.nth Nat.Prime ∧
      (∀ q : ℕ, q.Prime → q ∣ m1 → q < r.succ.nth Nat.Prime - r.nth Nat.Prime) ∧
      (∀ q : ℕ, q.Prime → q ∣ m2 → q < r.succ.nth Nat.Prime - r.nth Nat.Prime)
end OMA.R_Erdos932_erdos_932_R1
end
-- STEP Erdos932.erdos_932.R1.H1
example : OMA.R_Erdos932_erdos_932_R1.H1 := by
  unfold OMA.R_Erdos932_erdos_932_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos932.erdos_932.R1.H1
-- END Erdos932.erdos_932.R1

-- BEGIN Erdos933.erdos_933.R1
section

/-!
Reduction of Erdos933.erdos_933 (a concrete-type problem, no universe issues).

H1 is the upstream-proved base case of Erdos: for infinitely many n the quantity
2^k(n) 3^l(n) exceeds n log n (fully proved in the FormalConjectures module).
H2 is the genuinely open amplification core: if the exceedance holds infinitely
often at level C, then it holds infinitely often at level C+1.  Iterating H2 from
the proved level C = 1 makes the ratio unbounded infinitely often, which is
exactly the EReal limsup = top assertion of the target.

-- Credit: @PetrouilFan
-/

open Filter
open scoped Topology

namespace OMA.R_Erdos933_erdos_933_R1

/-- Upstream-proved base case: Erdos933.variants.lower_bound (full proof in the module). -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | (n : ℝ) * Real.log (n : ℝ) <
    ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ)}

/-- Genuinely open amplification core: the lower bound can be raised by one infinitely often. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C →
    Set.Infinite {n : ℕ | C * (n : ℝ) * Real.log (n : ℝ) <
      ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ)} →
    Set.Infinite {n : ℕ | (C + 1) * (n : ℝ) * Real.log (n : ℝ) <
      ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ)}
end OMA.R_Erdos933_erdos_933_R1
end
-- STEP Erdos933.erdos_933.R1.H1
example : OMA.R_Erdos933_erdos_933_R1.H1 := by
  unfold OMA.R_Erdos933_erdos_933_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos933.erdos_933.R1.H1
-- END Erdos933.erdos_933.R1

-- BEGIN Erdos933.erdos_933.variants.mahler.R1
section

/-! Mahler's bound 2^k 3^l < n^(1 + o(1)) for the part of n (n + 1) composed of 2 and 3.
Mahler, Über den grössten Primteiler spezieller Polynome zweiten Grades, Arch. Math.
Naturvid. 41 (1935), gives for every fixed eps > 0 that the part of n (n + 1) composed of
primes from a fixed finite set is below n^(1 + eps) for all large n; that is H1 for the set
{2, 3}. Passing from a bound for every eps to a single exponent 1 + c(n) with c(n) tending
to 0 is a statement about an arbitrary real sequence. -/

namespace OMA.R_Erdos933_erdos_933_variants_mahler_R1
open Filter Asymptotics

/-- Mahler: for every eps > 0, the {2, 3}-part of n (n + 1) is below n^(1 + eps) for large n. -/
def H1 : Prop := ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) < (n : ℝ) ^ (1 + ε)

/-- A sequence that is eventually below n^(1 + eps) for every eps > 0 is eventually below
n^(1 + c(n)) for some c(n) tending to 0. -/
def H2 : Prop := ∀ F : ℕ → ℝ,
  (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, F n < (n : ℝ) ^ (1 + ε)) →
  ∃ c : ℕ → ℝ, (c =o[atTop] (1 : ℕ → ℝ)) ∧ ∀ᶠ n in atTop, F n < (n : ℝ) ^ (1 + c n)
end OMA.R_Erdos933_erdos_933_variants_mahler_R1
end
-- STEP Erdos933.erdos_933.variants.mahler.R1.H2
example : OMA.R_Erdos933_erdos_933_variants_mahler_R1.H2 := by
  unfold OMA.R_Erdos933_erdos_933_variants_mahler_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos933.erdos_933.variants.mahler.R1.H2
-- END Erdos933.erdos_933.variants.mahler.R1

-- BEGIN Erdos934.erdos_934.variants.h_two.R1
section

-- Reduction Erdos934.erdos_934.variants.h_two.R1 of Erdős Problem 934 — h two
-- Credit: @luciusacarr
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `h₂(d) ≤ 5d²/4 + 1`, with equality for even `d`

* `H1` is the extremal construction: for even `d`, the blow-up of the `5`-cycle with `d / 2`
  vertices per class has maximum degree `d`, `5d²/4` edges, and no two edges at distance `≥ 2`
  (no induced `2K₂`).
* `H2` is the theorem of Chung, Gyárfás, Tuza and Trotter: every graph with maximum degree at most
  `d` and at least `⌊5d²/4⌋ + 1` edges has two edges at distance at least `2`.
-/

namespace OMA.R_Erdos934_erdos_934_variants_h_two_R1

open Erdos934

/-- The blow-up of `C₅`: for even `d`, a graph of maximum degree at most `d` with at least
`5d²/4` edges and no two edges at distance at least `2`. -/
def H1 : Prop :=
  ∀ d : ℕ, Even d → ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) ∧ 5 * d ^ 2 / 4 ≤ G.edgeSet.ncard ∧ ¬ HasFarEdges G 2

/-- Chung–Gyárfás–Tuza–Trotter: maximum degree at most `d` and at least `⌊(5d² + 4)/4⌋` edges
force two edges at distance at least `2`. -/
def H2 : Prop :=
  ∀ (d n : ℕ) (G : SimpleGraph (Fin n)), (∀ v, (G.neighborSet v).ncard ≤ d) →
    (5 * d ^ 2 + 4) / 4 ≤ G.edgeSet.ncard → HasFarEdges G 2
end OMA.R_Erdos934_erdos_934_variants_h_two_R1
end
-- STEP Erdos934.erdos_934.variants.h_two.R1.H1
example : OMA.R_Erdos934_erdos_934_variants_h_two_R1.H1 := by
  unfold OMA.R_Erdos934_erdos_934_variants_h_two_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos934.erdos_934.variants.h_two.R1.H1
-- STEP Erdos934.erdos_934.variants.h_two.R1.H2
example : OMA.R_Erdos934_erdos_934_variants_h_two_R1.H2 := by
  unfold OMA.R_Erdos934_erdos_934_variants_h_two_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos934.erdos_934.variants.h_two.R1.H2
-- END Erdos934.erdos_934.variants.h_two.R1

-- BEGIN Erdos935.erdos_935.parts.i.R1
section

-- Reduction Erdos935.erdos_935.parts.i.R1 of Erdős Problem 935 (Part i)
-- Credit: @Oceanswave

/-!
# Primorial Factor-Splitting Reduction of Erdős Problem 935 (Part i)

Reduces Erdős Problem 935(i) (`Q_2(n(n+1)⋯(n+ℓ)) < n^(2+ε)` eventually for every `ε > 0, ℓ ≥ 1`)
into two exact, lossless components:
1. `H1`: **Primorial Powerful-Part Splitting** — every prime `p > ℓ` divides at most one integer in
   `[n, n+ℓ]`, while primes `p ≤ ℓ` contribute at most a constant factor `(∏_{p ≤ ℓ} p)^(ℓ+1)`
   beyond `∏_{m=n}^{n+ℓ} Q_2(m)`; thus the product-of-powerful-parts bound `∏_{m=n}^{n+ℓ} Q_2(m) < n^(2+ε)`
   implies `Q_2(∏_{m=n}^{n+ℓ} m) < n^(2+ε)`.
2. `H2`: **Individual-Factor Powerful-Part Conjecture (Erdős 367 / 935(i) Core)** — for every
   `ε > 0` and `ℓ ≥ 1`, eventually `∏_{m=n}^{n+ℓ} Q_2(m) < n^(2+ε)`.
-/

namespace OMA.R_Erdos935_erdos_935_parts_i_R1

open Filter
open scoped Classical

/-- Primorial powerful-part splitting: an eventual `n^(2+ε)` upper bound on the product of
individual powerful parts `∏_{m=n}^{n+ℓ} B 2 m` implies the same asymptotic bound on the powerful
part of the product `B 2 (∏_{m=n}^{n+ℓ} m)`. -/
def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
    ((∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)) →
  ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
    ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)

/-- Individual-factor powerful-part core: for every `ε > 0` and `ℓ ≥ 1`, for all sufficiently large
`n`, the product of the individual 2-full parts `∏_{m=n}^{n+ℓ} B 2 m` is strictly less than
`n ^ (2 + ε)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
    ((∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)
end OMA.R_Erdos935_erdos_935_parts_i_R1
end
-- STEP Erdos935.erdos_935.parts.i.R1.H1
example : OMA.R_Erdos935_erdos_935_parts_i_R1.H1 := by
  unfold OMA.R_Erdos935_erdos_935_parts_i_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos935.erdos_935.parts.i.R1.H1
-- END Erdos935.erdos_935.parts.i.R1

-- BEGIN Erdos935.erdos_935.parts.iii.R1
section

-- Reduction Erdos935.erdos_935.parts.iii.R1 of Erdős Problem 935 (Part iii)
-- Credit: @Oceanswave

/-!
# Primorial Base-Case (`ℓ = 2`) Reduction of Erdős Problem 935 (Part iii)

Reduces Erdős Problem 935(iii) (`Q_2(n(n+1)⋯(n+ℓ)) / n^(ℓ+1) → 0` for all `ℓ ≥ 2`) to the single
base case `ℓ = 2`:
1. `H1`: **Primorial Reduction from Arbitrary `ℓ ≥ 2` to `ℓ = 2`** — any prime `p` dividing both
   `A = n(n+1)(n+2)` and `B = (n+3)⋯(n+ℓ)` satisfies `p ≤ ℓ`, yielding the exact divisibility
   `Q_2(A * B) ∣ (∏_{p ≤ ℓ} p) * Q_2(A) * B` and hence `Q_2(A * B) / n^(ℓ+1) → 0` from `ℓ = 2`.
2. `H2`: **Consecutive-Triple Core (`ℓ = 2`)** — `Q_2(n(n+1)(n+2)) / n^3 → 0` as `n → ∞`.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1

open Filter
open scoped Classical

/-- Primorial reduction to `ℓ = 2`: `Q_2(n(n+1)(n+2)) / n^3 → 0` implies
`Q_2(n(n+1)⋯(n+ℓ)) / n^(ℓ+1) → 0` for every `ℓ ≥ 2`. -/
def H1 : Prop :=
  Tendsto
    (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ) / (n : ℝ) ^ 3)
    atTop (nhds 0) →
  ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
    (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
    atTop (nhds 0)

/-- Consecutive-triple powerful-part core (`ℓ = 2`): `Q_2(n(n+1)(n+2)) / n^3 → 0` as `n → ∞`. -/
def H2 : Prop :=
  Tendsto
    (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ) / (n : ℝ) ^ 3)
    atTop (nhds 0)
end OMA.R_Erdos935_erdos_935_parts_iii_R1
end
-- STEP Erdos935.erdos_935.parts.iii.R1.H1
example : OMA.R_Erdos935_erdos_935_parts_iii_R1.H1 := by
  unfold OMA.R_Erdos935_erdos_935_parts_iii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos935.erdos_935.parts.iii.R1.H1
-- END Erdos935.erdos_935.parts.iii.R1

-- BEGIN Erdos936.erdos_936.variants.factorial_add_one.R1
section

/-!
The factorial-plus-one case of the conditional argument of Cushing and
Pascoe, Theorem 4.1 of [Powerful numbers and the ABC-conjecture](https://arxiv.org/abs/1611.01192).
A fixed exponent of 3/2 in an abc bound suffices for the triples
(1, n!, n!+1). The radical of n! is the primorial of n.
-/

open Finset Filter Nat

namespace OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1

/-- The square of the radical divides each positive powerful number. -/
def H1 : Prop :=
  ∀ c : ℕ, 0 < c → c.Powerful → (∏ p ∈ c.primeFactors, p) ^ 2 ∣ c

/-- Factorials eventually dominate every fixed power of the primorial. -/
def H2 : Prop :=
  ∀ C e : ℕ, ∀ᶠ n : ℕ in atTop, C * (primorial n) ^ e < n.factorial

/-- The remaining abc estimate for factorials, written with integer powers. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ,
    let c := n.factorial + 1
    c ^ 2 ≤ C * (primorial n * (∏ p ∈ c.primeFactors, p)) ^ 3

section Proof
end Proof
end OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1
end
-- STEP Erdos936.erdos_936.variants.factorial_add_one.R1.H1
example : OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1.H1 := by
  unfold OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos936.erdos_936.variants.factorial_add_one.R1.H1
-- STEP Erdos936.erdos_936.variants.factorial_add_one.R1.H2
example : OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1.H2 := by
  unfold OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos936.erdos_936.variants.factorial_add_one.R1.H2
-- END Erdos936.erdos_936.variants.factorial_add_one.R1

-- BEGIN Erdos936.erdos_936.variants.factorial_sub_one.R1
section

-- Reduction Erdos936.erdos_936.variants.factorial_sub_one.R1 of Erdős Problem 936 (n! - 1 case)
-- Source: Cushing and Pascoe, Powerful numbers and the ABC-conjecture, arXiv:1611.01192
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# n! - 1 is powerful only finitely often, from an abc estimate

The factorial-minus-one case of the conditional argument of Cushing and Pascoe, Theorem 4.1 of
*Powerful numbers and the ABC-conjecture* (arXiv:1611.01192). It mirrors the merged reduction
`Erdos936.erdos_936.variants.factorial_add_one.R1` (by @dk8827).

* `H1` (elementary): the square of the radical divides each positive powerful number. This is
  word for word `H1` of `Erdos936.erdos_936.variants.factorial_add_one.R1`.
* `H2` (elementary): factorials eventually dominate every fixed power of the primorial. This is
  word for word `H2` of `Erdos936.erdos_936.variants.factorial_add_one.R1`.
* `H3` (open core): the abc inequality with exponent 3/2 for the triples `(1, n! - 1, n!)`,
  whose radical is `primorial n * rad (n! - 1)`. It is a special case of the abc conjecture with
  `ε = 1/2`, written with integer powers.

`main`: if `c = n! - 1` is powerful then `rad c ^ 2 ≤ c < n!` by `H1`. Squaring `H3` gives
`(n!)^4 ≤ C^2 (primorial n)^6 (rad c)^6 ≤ C^2 (primorial n)^6 (n!)^3`, so
`n! ≤ C^2 (primorial n)^6`, which fails for large `n` by `H2`.
-/

open Finset Filter Nat

namespace OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1

/-- The square of the radical divides each positive powerful number. -/
def H1 : Prop :=
  ∀ c : ℕ, 0 < c → c.Powerful → (∏ p ∈ c.primeFactors, p) ^ 2 ∣ c

/-- Factorials eventually dominate every fixed power of the primorial. -/
def H2 : Prop :=
  ∀ C e : ℕ, ∀ᶠ n : ℕ in atTop, C * (primorial n) ^ e < n.factorial

/-- The abc estimate with exponent 3/2 for the triples `(1, n! - 1, n!)`, written with
integer powers. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ,
    let c := n.factorial - 1
    n.factorial ^ 2 ≤ C * (primorial n * (∏ p ∈ c.primeFactors, p)) ^ 3
end OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1
end
-- STEP Erdos936.erdos_936.variants.factorial_sub_one.R1.H1
example : OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1.H1 := by
  unfold OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos936.erdos_936.variants.factorial_sub_one.R1.H1
-- STEP Erdos936.erdos_936.variants.factorial_sub_one.R1.H2
example : OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1.H2 := by
  unfold OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos936.erdos_936.variants.factorial_sub_one.R1.H2
-- END Erdos936.erdos_936.variants.factorial_sub_one.R1

-- BEGIN Erdos936.erdos_936.variants.two_pow_sub_one.R1
section

-- Reduction Erdos936.erdos_936.variants.two_pow_sub_one.R1 of Erdős Problem 936 (2^n - 1 case)
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# 2^n - 1 is powerful only finitely often, from an abc estimate

The conditional argument for the Mersenne case of Erdős Problem 936. Under the abc conjecture
the answer is yes (CrowdMath, see erdosproblems.com/936; compare Cushing and Pascoe,
*Powerful numbers and the ABC-conjecture*, arXiv:1611.01192, for the factorial case).

* `H1` (elementary): the square of the radical divides each positive powerful number. This is
  word for word `H1` of `Erdos936.erdos_936.variants.factorial_add_one.R1`.
* `H2` (open core): the abc inequality with exponent 3/2 for the triples `(1, 2^n - 1, 2^n)`,
  whose radical is `2 * rad (2^n - 1)`. It is a special case of the abc conjecture with
  `ε = 1/2`, written with integer powers.

`main`: if `c = 2^n - 1` is powerful then `rad c ^ 2 ≤ c < 2^n` by `H1`. Squaring `H2` gives
`(2^n)^4 ≤ 64 C^2 (rad c)^6 ≤ 64 C^2 (2^n)^3`, so `2^n ≤ 64 C^2`, which fails for large `n`.
-/

open Finset Filter Nat

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1

/-- The square of the radical divides each positive powerful number. -/
def H1 : Prop :=
  ∀ c : ℕ, 0 < c → c.Powerful → (∏ p ∈ c.primeFactors, p) ^ 2 ∣ c

/-- The abc estimate with exponent 3/2 for the triples `(1, 2^n - 1, 2^n)`, written with
integer powers. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ,
    let c := 2 ^ n - 1
    (2 ^ n) ^ 2 ≤ C * (2 * ∏ p ∈ c.primeFactors, p) ^ 3
end OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1
end
-- STEP Erdos936.erdos_936.variants.two_pow_sub_one.R1.H1
example : OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1.H1 := by
  unfold OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos936.erdos_936.variants.two_pow_sub_one.R1.H1
-- END Erdos936.erdos_936.variants.two_pow_sub_one.R1

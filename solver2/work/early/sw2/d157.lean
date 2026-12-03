import Mathlib
import FormalConjectures.Paper.PudlakFiniteDomainConjectures
import FormalConjectures.Paper.ReedOmegaDeltaChi
import FormalConjectures.Wikipedia.IntegerFactorization
import FormalConjectures.Wikipedia.PollocksConjecture
import FormalConjectures.Wikipedia.PowerfulNumbersDensity
import FormalConjectures.Wikipedia.RamanujanTau
import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Nat.Dist
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.FinCases
set_option maxHeartbeats 40000

-- BEGIN PollocksConjecture.pollock_tetrahedral.salzer_levine.R1
section

-- Reduction PollocksConjecture.pollock_tetrahedral.salzer_levine.R1 of the Salzer-Levine strengthening of Pollock's conjecture
-- Credit: @ivillar
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Salzer and Levine found by computation that 343867 is not a sum of four tetrahedral numbers, and
conjectured that it is the largest such number. `H1` is their computation: no four tetrahedral
numbers add up to 343867, a search over all quadruples of the 127 tetrahedral numbers below it.
`H2` is the open part: every larger number is a sum of four tetrahedral numbers.
-/

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1

/-- Salzer and Levine: 343867 is not a sum of four tetrahedral numbers. -/
def H1 : Prop := (343867 : ℕ) ∈ PollocksConjecture.NotSumOfFourTetrahedral

/-- The open part: a number that is not a sum of four tetrahedral numbers is at most 343867. -/
def H2 : Prop := ∀ N ∈ PollocksConjecture.NotSumOfFourTetrahedral, N ≤ 343867
end OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1
end
-- STEP PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H1
example : OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1.H1 := by
  unfold OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H1
-- END PollocksConjecture.pollock_tetrahedral.salzer_levine.R1

-- BEGIN PolyTime.isPolyTime_primeFactorsList.R1
section

/-!
# Recovering the factor list from factorial coprimality

For odd inputs, a common prime factor of `n` and `b!` detects a prime factor
of `n` at most `b`. The guarded comparison, binary search, and repeated
division below reconstruct the full list using only bounds up to the square
root in the coprimality queries.

Credit: @neiam00
-/

namespace OMA.R_PolyTime_isPolyTime_primeFactorsList_R1

open ComplexityTheory

/-- Detect a shared prime factor of an odd input and a factorial, up to the square
root of the input. Only the coprimality bit is required. -/
def H1 : Prop :=
  ∃ query : ℕ × ℕ → Bool, IsPolyTime query ∧
    ∀ n b : ℕ, 3 ≤ n → ¬ 2 ∣ n → 2 ≤ b → b * b ≤ n →
      (query (n, b) = true ↔ ¬ n.Coprime b.factorial)

/-- Extend a promised comparison to all bounds using parity, comparisons, and integer square root. -/
def H2 : Prop :=
  ∀ query : ℕ × ℕ → Bool, IsPolyTime query →
    ∃ full : ℕ × ℕ → Bool, IsPolyTime full ∧
      ∀ n b : ℕ, full (n, b) =
        if b < 2 then false
        else if n ≤ b then true
        else if 2 ∣ n then true
        else if 2 ≤ min b n.sqrt then query (n, min b n.sqrt)
        else false

/-- Binary search makes one comparison per input bit for each input at least two. -/
def H3 : Prop :=
  ∀ query : ℕ × ℕ → Bool, IsPolyTime query →
    IsPolyTime (fun n : ℕ =>
      if n < 2 then 2 - n
      else (Nat.rec (motive := fun _ => ℕ → ℕ) id
        (fun i search low =>
          if query (n, low + 2 ^ i - 1) then search low else search (low + 2 ^ i))
        (n.log2 + 1)) 0)

/-- Emit a list by making at most one division per input bit, for any polynomial-time divisor function. -/
def H4 : Prop :=
  ∀ d : ℕ → ℕ, IsPolyTime d →
    IsPolyTime (fun n : ℕ =>
      (Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
        (fun _ loop x => if x < 2 then [] else d x :: loop (x / d x)) n.log2) n)

/-- After the remaining comparisons, the dyadic interval is a singleton containing the threshold. -/
theorem binary_threshold (query : Nat → Bool) (target : Nat)
    (hq : ∀ b, query b = true ↔ target ≤ b) (k lo : Nat)
    (hlo : lo ≤ target) (hhi : target < lo + 2 ^ k) :
    (Nat.rec (motive := fun _ => Nat → Nat) id
      (fun i search low =>
        if query (low + 2 ^ i - 1) then search low else search (low + 2 ^ i)) k) lo = target := by
  induction k generalizing lo with
  | zero =>
    change lo = target
    simp only [Nat.pow_zero] at hhi
    omega
  | succ k ih =>
    change (if query (lo + 2 ^ k - 1) then _ else _) = target
    rw [Nat.pow_succ] at hhi
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    split
    next h =>
      apply ih lo hlo
      have := (hq _).mp h
      omega
    next h =>
      apply ih (lo + 2 ^ k)
      · have : ¬ target ≤ lo + 2 ^ k - 1 := fun ht => h ((hq _).mpr ht)
        omega
      · omega

theorem find_bounded_threshold (query : Nat → Bool) (target n : Nat)
    (hq : ∀ b, query b = true ↔ target ≤ b) (hn : target ≤ n) :
    (Nat.rec (motive := fun _ => Nat → Nat) id
      (fun i search low =>
        if query (low + 2 ^ i - 1) then search low else search (low + 2 ^ i))
      (n.log2 + 1)) 0 = target := by
  apply binary_threshold query target hq (n.log2 + 1) 0 (Nat.zero_le _)
  simpa only [Nat.zero_add] using Nat.lt_of_le_of_lt hn (Nat.lt_log2_self (n := n))

theorem log2_div_succ_le {n d : Nat} (hd : 2 ≤ d) (hn : d ≤ n) :
    (n / d).log2 + 1 ≤ n.log2 := by
  have hq : 0 < n / d := Nat.div_pos hn (by omega)
  apply (Nat.le_log2 (by omega : n ≠ 0)).2
  rw [Nat.pow_succ]
  calc
    2 ^ (n / d).log2 * 2 ≤ (n / d) * d :=
      Nat.mul_le_mul (Nat.log2_self_le (by omega)) hd
    _ ≤ n := Nat.div_mul_le_self n d

/-- Each division reduces the binary logarithm by at least one, so this much fuel suffices. -/
theorem bounded_descent (d : Nat → Nat) (f : Nat → List Nat)
    (hdiv : ∀ k, 2 ≤ d (k + 2) ∧ d (k + 2) ≤ k + 2)
    (h0 : f 0 = []) (h1 : f 1 = [])
    (hstep : ∀ k, f (k + 2) = d (k + 2) :: f ((k + 2) / d (k + 2)))
    (fuel n : Nat) (hf : n.log2 ≤ fuel) :
    (Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
      (fun _ loop x => if x < 2 then [] else d x :: loop (x / d x)) fuel) n = f n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n < 2 := by
      by_cases h : n < 2
      · exact h
      · have hlog : 1 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr (by omega)
        omega
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact h0.symm
    · exact h1.symm
  | succ fuel ih =>
    cases n with
    | zero => exact h0.symm
    | succ m =>
      cases m with
      | zero => exact h1.symm
      | succ k =>
        obtain ⟨hd, hn⟩ := hdiv k
        have hsmall := log2_div_succ_le hd hn
        change (if k + 2 < 2 then [] else d (k + 2) :: _) = f (k + 2)
        rw [if_neg (by omega : ¬ k + 2 < 2), hstep k]
        change (k + 2).log2 ≤ fuel + 1 at hf
        exact congrArg (List.cons _) (ih ((k + 2) / d (k + 2)) (by omega))
end OMA.R_PolyTime_isPolyTime_primeFactorsList_R1
end
-- STEP PolyTime.isPolyTime_primeFactorsList.R1.H2
example : OMA.R_PolyTime_isPolyTime_primeFactorsList_R1.H2 := by
  unfold OMA.R_PolyTime_isPolyTime_primeFactorsList_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PolyTime.isPolyTime_primeFactorsList.R1.H2
-- STEP PolyTime.isPolyTime_primeFactorsList.R1.H3
example : OMA.R_PolyTime_isPolyTime_primeFactorsList_R1.H3 := by
  unfold OMA.R_PolyTime_isPolyTime_primeFactorsList_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PolyTime.isPolyTime_primeFactorsList.R1.H3
-- STEP PolyTime.isPolyTime_primeFactorsList.R1.H4
example : OMA.R_PolyTime_isPolyTime_primeFactorsList_R1.H4 := by
  unfold OMA.R_PolyTime_isPolyTime_primeFactorsList_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PolyTime.isPolyTime_primeFactorsList.R1.H4
-- END PolyTime.isPolyTime_primeFactorsList.R1

-- BEGIN PowerfulNumbersDensity.error_term_improvement.R1
section

/-! # A variable cutoff for the powerful-number counting error

Separate cancellation of the Möbius function from the two estimates on opposite
sides of the divisor cutoff. Choosing the cutoff after the Mertens exponent is
given allows every exponent strictly below one. Explicitly, the saving is
(1-a)/(3(44-14a)). For example, a Mertens exponent of 3/5 gives a saving of
1/267 with the cutoff exponent 25/178.
-/

namespace OMA.R_PowerfulNumbersDensity_error_term_improvement_R1

open Finset Filter Asymptotics PowerfulNumbersDensity
open scoped ArithmeticFunction.Moebius

/-- Any fixed power saving in the summatory Möbius function suffices. -/
def H1 : Prop :=
  ∃ a C : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 ≤ C ∧
  ∀ n : ℕ, |∑ k ∈ Ioc 0 n, (μ k : ℝ)| ≤ C * (n : ℝ) ^ a

/-- Bound the discarded divisors after truncating the Möbius convolution at x^t.
Interchange the divisor sum with the count of pairs and use cancellation on intervals. -/
def H2 : Prop :=
  let S (n : ℕ) := #{p ∈ Icc 1 n ×ˢ Icc 1 n | p.1 ^ 2 * p.2 ^ 3 ≤ n}
  let L (x t : ℝ) := ∑ d ∈ Icc 1 ⌊x ^ t⌋₊, (μ d : ℝ) * (S (⌊x⌋₊ / d ^ 6) : ℝ)
  ∀ a C t : ℝ, 0 ≤ a → a < 1 → 0 ≤ C → 0 < t → t < 1 / 6 →
    (∀ n : ℕ, |∑ k ∈ Ioc 0 n, (μ k : ℝ)| ≤ C * (n : ℝ) ^ a) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x →
      |(Q x : ℝ) - L x t| ≤ K * x ^ (1 / 2 + (a - 3) * t)

/-- Expand the retained divisor sum. The lattice-point error gives the first power,
and the tails of the two Möbius Dirichlet sums give the other two. -/
def H3 : Prop :=
  let S (n : ℕ) := #{p ∈ Icc 1 n ×ˢ Icc 1 n | p.1 ^ 2 * p.2 ^ 3 ≤ n}
  let L (x t : ℝ) := ∑ d ∈ Icc 1 ⌊x ^ t⌋₊, (μ d : ℝ) * (S (⌊x⌋₊ / d ^ 6) : ℝ)
  ∀ a C t : ℝ, 0 ≤ a → a < 1 → 0 ≤ C → 0 < t → t < 1 / 6 →
    (∀ n : ℕ, |∑ k ∈ Ioc 0 n, (μ k : ℝ)| ≤ C * (n : ℝ) ^ a) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x →
      |L x t - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)| ≤
        K * (x ^ ((1 + t) / 7) + x ^ (1 / 2 + (a - 3) * t) + x ^ (1 / 3 + (a - 2) * t))


end OMA.R_PowerfulNumbersDensity_error_term_improvement_R1
end
-- STEP PowerfulNumbersDensity.error_term_improvement.R1.H2
example : OMA.R_PowerfulNumbersDensity_error_term_improvement_R1.H2 := by
  unfold OMA.R_PowerfulNumbersDensity_error_term_improvement_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PowerfulNumbersDensity.error_term_improvement.R1.H2
-- STEP PowerfulNumbersDensity.error_term_improvement.R1.H3
example : OMA.R_PowerfulNumbersDensity_error_term_improvement_R1.H3 := by
  unfold OMA.R_PowerfulNumbersDensity_error_term_improvement_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PowerfulNumbersDensity.error_term_improvement.R1.H3
-- END PowerfulNumbersDensity.error_term_improvement.R1

-- BEGIN PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP.R1
section

/-! # Polynomial-time retractions and optimal proof systems -/
-- Credit: @steveDOTdigital
namespace OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_variants_exists_of_P_eq_NP_R1
open ComplexityTheory PudlakFiniteDomain

-- On acceptance keep the input word, otherwise return a fixed word.
def H1 : Prop := ∀ (L : DecisionProblem) (fallback : List Bool), IsPolyTime L →
    IsPolyTime (fun w => if L w then w else fallback)

-- A polynomial-time retraction onto the language is an optimal proof system.
-- The competing proof system itself supplies the translation.
def H2 : Prop := ∀ (L : DecisionProblem) (r : List Bool → List Bool), IsPolyTime r →
    (∀ w, L (r w) = true) → (∀ w, L w = true → r w = w) → IsPOptimalProofSystem L r
end OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_variants_exists_of_P_eq_NP_R1
end
-- STEP PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP.R1.H1
example : OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_variants_exists_of_P_eq_NP_R1.H1 := by
  unfold OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_variants_exists_of_P_eq_NP_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP.R1.H1
-- STEP PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP.R1.H2
example : OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_variants_exists_of_P_eq_NP_R1.H2 := by
  unfold OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_variants_exists_of_P_eq_NP_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP.R1.H2
-- END PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP.R1

-- ANC R RamanujanTau.lehmer_ramanujan_tau.R1
section

/-!
Lehmer's prime reduction, with Ramanujan's congruences modulo 691 and 23.
The coefficient calculation modulo 23 is proved directly from the defining Euler product.
-/

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1

open PowerSeries PowerSeries.WithPiTopology RamanujanTau

/-- Coprime multiplicativity of the Euler product coefficients. -/
def H1 : Prop := ∀ a b : ℕ, a.Coprime b → τ (a*b) = τ a * τ b

/-- The Hecke recurrence away from 23. The powers of 23 are handled directly. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p ≠ 23 → ∀ n : ℕ,
  τ (p^(n+2)) = τ p * τ (p^(n+1)) - (p : ℤ)^11 * τ (p^n)

/-- Ramanujan's congruence at primes, using the least nonnegative residues. -/
def H3 : Prop := ∀ p : ℕ, p.Prime →
  τ p % 691 = (((1 + (p % 691)^11) % 691 : ℕ) : ℤ)

/-- The remaining primes pass two congruence tests. The second is a signed
pentagonal-number sum that can be evaluated with integer arithmetic. -/
def H4 : Prop :=
  let w := fun m : ℕ =>
      let t := (Nat.sqrt (24*m+1)+1)/6
      if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23)^t else 0
  ∀ p : ℕ, p.Prime → 5527 ≤ p → p % 691 = 690 →
    (∑ j ∈ Finset.range ((p-1)/23+1), w j * w (p-1-23*j)) = 0 → τ p ≠ 0

lemma euler_product : Δ = X * pentagonalSeries ℤ ^ 24 := by
  unfold Δ
  congr 1
  rw [tprod_pnat_eq_tprod_succ (f := fun n => ((1 : PowerSeries ℤ) - X ^ n)^24)]
  rw [(multipliable_one_sub_X_pow ℤ).tprod_pow, tprod_one_sub_X_pow]

lemma euler_mod : map (Int.castRingHom (ZMod 23)) (pentagonalSeries ℤ) =
    pentagonalSeries (ZMod 23) := by
  ext n
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp [coeff_map]
  · simp [coeff_map, coeff_pentagonalSeries_eq_zero _ hn]

lemma delta_mod : map (Int.castRingHom (ZMod 23)) Δ =
    X * (expand 23 (by decide) (pentagonalSeries (ZMod 23)) * pentagonalSeries (ZMod 23)) := by
  rw [euler_product, map_mul, map_pow, map_X, euler_mod, show 24 = 23+1 by rfl, pow_succ]
  congr 2
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  have h := MvPowerSeries.map_frobenius_expand (f := pentagonalSeries (ZMod 23)) 23 (by decide)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm

lemma pentagonal_shift (j : ℤ) : pentagonal (4-23*j) = 529*pentagonal j+22 := by
  have h := two_mul_natCast_pentagonal (4-23*j)
  have h' := two_mul_natCast_pentagonal j
  zify
  nlinarith

lemma pentagonal_index {i : ℤ} {n : ℕ} (hi : pentagonal i = 23*n+22) :
    ∃ j : ℤ, i = 4-23*j := by
  have hi' := two_mul_natCast_pentagonal i
  rw [hi] at hi'
  push_cast at hi'
  have hz : (23 : ℤ) ∣ (6*i-1)^2 := ⟨24*n+23, by nlinarith⟩
  have hp : Prime (23 : ℤ) := by norm_num
  obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow hz
  exact ⟨(4-i)/23, by omega⟩

lemma pentagonal_section (n : ℕ) :
    coeff (23*n+22) (pentagonalSeries (ZMod 23)) =
    coeff n (expand 23 (by decide) (pentagonalSeries (ZMod 23))) := by
  by_cases hm : 23*n+22 ∈ Set.range pentagonal
  · obtain ⟨i, hi⟩ := hm
    obtain ⟨j, rfl⟩ := pentagonal_index hi
    have h : n = 23*pentagonal j := by rw [pentagonal_shift] at hi; omega
    rw [← hi, h, coeff_expand_mul, coeff_pentagonalSeries_pentagonal,
      coeff_pentagonalSeries_pentagonal]
    have hh : (4-23*j).negOnePow = j.negOnePow :=
      (Int.negOnePow_eq_iff _ _).mpr ⟨2-12*j, by ring⟩
    rw [hh]
  · rw [coeff_pentagonalSeries_eq_zero _ hm, coeff_expand]
    split_ifs with hd
    · apply Eq.symm
      apply coeff_pentagonalSeries_eq_zero
      rintro ⟨j, hj⟩
      apply hm
      refine ⟨4-23*j, ?_⟩
      rw [pentagonal_shift, hj]
      obtain ⟨v,rfl⟩ := hd
      omega
    · rfl

/-- Coefficient formula for multiplication by a series in X to the power 23. -/
lemma coeff_expand_product (f g : PowerSeries (ZMod 23)) (n : ℕ) :
    coeff n (expand 23 (by decide) g * f) =
    ∑ j ∈ Finset.range (n/23+1), coeff j g * coeff (n-23*j) f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let S := (Finset.range (n/23+1)).image (fun j => 23*j)
  have hsub : S ⊆ Finset.range (n+1) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_range] at hj ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j _
      simp only [coeff_expand_mul]
    · intro x hx y hy h; dsimp at h; omega
  · intro x hx hmiss
    have hd : ¬ 23 ∣ x := by
      rintro ⟨j,rfl⟩
      apply hmiss
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega), rfl⟩
    simp [coeff_expand_of_not_dvd _ _ _ hd]

lemma section_product (f g : PowerSeries (ZMod 23)) (n : ℕ) :
    coeff (23*n+22) (expand 23 (by decide) g * f) =
    coeff n (g * PowerSeries.mk (fun j => coeff (23*j+22) f)) := by
  rw [coeff_expand_product, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show (23*n+22)/23 = n by omega]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp only [coeff_mk]
  rw [show 23*n+22-23*j = 23*(n-j)+22 by omega]

lemma tau_mul_23 (n : ℕ) : (τ (23*n) : ZMod 23) = (τ n : ZMod 23) := by
  cases n with
  | zero => rfl
  | succ n =>
    change (Int.castRingHom (ZMod 23)) (coeff _ Δ) = (Int.castRingHom (ZMod 23)) (coeff _ Δ)
    rw [← coeff_map, ← coeff_map, delta_mod]
    rw [show 23*(n+1) = (23*n+22)+1 by omega, coeff_succ_X_mul, coeff_succ_X_mul, section_product]
    have h : PowerSeries.mk (fun j => coeff (23*j+22) (pentagonalSeries (ZMod 23))) =
        expand 23 (by decide) (pentagonalSeries (ZMod 23)) := by
      ext j
      simpa only [coeff_mk] using pentagonal_section j
    rw [h, mul_comm]

theorem tau_pow_23 (n : ℕ) : (τ (23^n) : ZMod 23) = 1 := by
  induction n with
  | zero => simp [τ_one]
  | succ n ih => simpa only [pow_succ', tau_mul_23] using ih

lemma pentagonal_weight (m : ℕ) :
    coeff m (pentagonalSeries (ZMod 23)) =
      let t := (Nat.sqrt (24*m+1)+1)/6
      if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23)^t else 0 := by
  dsimp only
  let t := (Nat.sqrt (24*m+1)+1)/6
  change _ = if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23)^t else 0
  by_cases hm : m ∈ Set.range pentagonal
  · obtain ⟨i, hi⟩ := hm
    have hs : 24*m+1 = (6*i-1).natAbs^2 := by
      have h := two_mul_natCast_pentagonal i
      rw [hi] at h
      zify
      rw [sq_abs]
      nlinarith
    have ht : t = i.natAbs := by
      dsimp [t]
      rw [hs, Nat.sqrt_eq']
      omega
    have hor : i = (t : ℤ) ∨ i = -(t : ℤ) := by rw [ht]; omega
    have hmem : pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m := by
      rcases hor with h | h
      · exact Or.inl (h ▸ hi)
      · exact Or.inr (h ▸ hi)
    rw [if_pos hmem, ← hi, coeff_pentagonalSeries_pentagonal]
    rcases hor with h | h <;> rw [h] <;> simp [Int.negOnePow]
  · have hno : ¬ (pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m) := by
      rintro (h | h)
      · exact hm ⟨_, h⟩
      · exact hm ⟨_, h⟩
    rw [if_neg hno, coeff_pentagonalSeries_eq_zero _ hm]

/-- Compute tau modulo 23 with a finite sum and integer square roots. -/
lemma tau_mod23_compute (n : ℕ) : (τ (n+1) : ZMod 23) =
    let w := fun m : ℕ =>
      let t := (Nat.sqrt (24*m+1)+1)/6
      if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23)^t else 0
    ∑ j ∈ Finset.range (n/23+1), w j * w (n-23*j) := by
  change (Int.castRingHom (ZMod 23)) (coeff (n+1) Δ) = _
  rw [← coeff_map, delta_mod, coeff_succ_X_mul, coeff_expand_product]
  simp only [pentagonal_weight]

lemma tau_1381 : (τ 1381 : ZMod 23) = -1 := by
  rw [show 1381 = 1380+1 by rfl, tau_mod23_compute]
  decide +kernel

lemma nonsquare_mod23 {n : ℕ} (hn : ∀ r : ZMod 23, r^2 ≠ (n : ZMod 23)) :
    (τ n : ZMod 23) = 0 := by
  cases n with
  | zero => simp [τ_zero]
  | succ n =>
    change (Int.castRingHom (ZMod 23)) (coeff (n+1) Δ) = 0
    rw [← coeff_map, delta_mod, coeff_succ_X_mul, coeff_expand_product]
    apply Finset.sum_eq_zero
    intro j hj
    apply mul_eq_zero_of_right
    apply coeff_pentagonalSeries_eq_zero
    rintro ⟨i, hi⟩
    have hle := Finset.mem_range.mp hj
    have hh := two_mul_natCast_pentagonal i
    rw [hi] at hh
    have ha : (n : ℤ) = ((n-23*j : ℕ) : ℤ) + 23*j := by omega
    have he : (6*i-1)^2 = (n+1 : ℤ) + 23*(((n-23*j : ℕ) : ℤ)-j) := by nlinarith
    have hcast := congrArg (Int.castRingHom (ZMod 23)) he
    apply hn (6*(i : ZMod 23)-1)
    push_cast at hcast ⊢
    have h23 : (23 : ZMod 23) = 0 := by decide
    simpa [h23] using hcast

lemma published_endpoint_mod23 : (τ 816212624008487344127999 : ZMod 23) = 0 := by
  apply nonsquare_mod23
  decide +kernel

/-- Any fixed lower cutoff still leaves primes passing both tests in the reduction. -/
lemma arbitrarily_large_survivors (N : ℕ) :
    ∃ p > N, p.Prime ∧ p % 691 = 690 ∧ (τ p : ZMod 23) = 0 := by
  obtain ⟨p, hs, hp, he⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (q := 15893) (a := 15892) (by decide) (by decide)
  have h691 : p ≡ 15892 [MOD 691] := he.of_dvd (by decide)
  have h23 : p ≡ 15892 [MOD 23] := he.of_dvd (by decide)
  change p % 691 = 690 at h691
  change p % 23 = 22 at h23
  refine ⟨p, hs, hp, h691, nonsquare_mod23 ?_⟩
  rw [← ZMod.natCast_mod p 23, h23]
  decide +kernel

lemma first_candidate {p : ℕ} (hp : p.Prime) (hr : p % 691 = 690) (hz : τ p = 0) :
    5527 ≤ p := by
  by_contra! h
  let k : Fin 8 := ⟨p/691, by omega⟩
  have hval : 691*k.val+690 = p := by dsimp [k]; omega
  have tab : ∀ j : Fin 8, (691*j.val+690).Prime →
      691*j.val+690 = 1381 ∨ 691*j.val+690 = 5527 := by
    intro j
    fin_cases j <;> norm_num
  have hc := tab k (hval ▸ hp)
  rw [hval] at hc
  obtain rfl : p = 1381 := by omega
  have hh := tau_1381
  rw [hz, Int.cast_zero] at hh
  exact (by decide : (0 : ZMod 23) ≠ -1) hh

lemma remove_prime_factors (p a : ℤ) (m : ℕ) (h : ¬ p^m ∣ a) :
    ∃ k < m, ∃ u : ℤ, a = p^k*u ∧ ¬ p ∣ u := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    by_cases hm : p^m ∣ a
    · obtain ⟨u, hu⟩ := hm
      refine ⟨m, by omega, u, hu, ?_⟩
      rintro ⟨v, hv⟩
      exact h ⟨v, by rw [hu, hv, pow_succ]; ring⟩
    · obtain ⟨k, hk, u, hu⟩ := ih hm
      exact ⟨k, by omega, u, hu⟩

/-- When the normalized second recurrence coefficient is divisible by p,
every normalized term is a unit modulo p. -/
lemma scaled_terms (f : ℕ → ℤ) (p d u v : ℤ) (hp : Prime p) (hu : ¬ p ∣ u)
    (h0 : f 0 = 1) (h1 : f 1 = d*u)
    (rec : ∀ n, f (n+2) = d*u*f (n+1) - (d^2*(p*v))*f n)
    (n : ℕ) : ∃ t, f n = d^n*t ∧ ¬ p ∣ t := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, by simp [h0], hp.not_dvd_one⟩
  | one => exact ⟨u, by simpa using h1, hu⟩
  | more n ih0 ih1 =>
    obtain ⟨s, hs, hps⟩ := ih0
    obtain ⟨t, ht, hpt⟩ := ih1
    refine ⟨u*t - p*v*s, ?_, ?_⟩
    · rw [rec, hs, ht, pow_succ, pow_succ]; ring
    · intro h
      have h' : p ∣ p*v*s := ⟨v*s, by ring⟩
      have hm : p ∣ u*t := by simpa using dvd_add h h'
      exact (hp.dvd_mul.mp hm).elim hu hpt

/-- With a nonnegative discriminant the signed terms grow away from zero. -/
lemma large_trace (f : ℕ → ℤ) (a b : ℤ) (hb : 0 < b) (hbig : 4*b ≤ a^2)
    (h0 : f 0 = 1) (h1 : f 1 = a) (rec : ∀ n, f (n+2) = a*f (n+1) - b*f n)
    (n : ℕ) : f n ≠ 0 := by
  let g (k : ℕ) := f k * a^k
  have gr (k : ℕ) : g (k+2) = a^2*(g (k+1) - b*g k) := by
    dsimp [g]
    rw [rec, pow_succ, pow_succ]
    ring
  have grow (k : ℕ) : 0 < g k ∧ 2*b*g k ≤ g (k+1) := by
    induction k with
    | zero =>
      dsimp [g]
      simp only [h0, h1, pow_zero, pow_one, mul_one]
      constructor <;> nlinarith
    | succ k ih =>
      obtain ⟨hpos, hstep⟩ := ih
      have hbpos := mul_pos hb hpos
      have hd : 0 ≤ g (k+1) - b*g k := by linarith
      have hmul := mul_le_mul_of_nonneg_right hbig hd
      have hs := mul_nonneg hb.le (sub_nonneg.mpr hstep)
      refine ⟨by linarith, ?_⟩
      rw [gr]
      nlinarith
  intro hz
  have h := (grow n).1
  simp [g, hz] at h

lemma residue_of_zero (cong : H3) {p : ℕ} (hp : p.Prime) (hz : τ p = 0) :
    p % 691 = 690 := by
  have h := cong p hp
  rw [hz] at h
  have table : ∀ r : Fin 691, (1+r.val^11)%691 = 0 → r.val = 690 := by decide +kernel
  exact table ⟨p%691, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)

lemma high_valuation {p : ℕ} (hp : p.Prime)
    (hcong : τ p % 691 = (((1 + (p % 691)^11) % 691 : ℕ) : ℤ))
    (hn : τ p ≠ 0) (h : (p : ℤ)^6 ∣ τ p) : 4*(p : ℤ)^11 ≤ (τ p)^2 := by
  obtain ⟨v, hv⟩ := h
  by_cases h2 : p = 2
  · subst p
    norm_num at hcong hv ⊢
    have hs : τ 2 ≤ -128 ∨ 128 ≤ τ 2 := by omega
    rcases hs with hs | hs
    · nlinarith [sq_nonneg (τ 2 + 128)]
    · nlinarith [sq_nonneg (τ 2 - 128)]
  by_cases h3 : p = 3
  · subst p
    norm_num at hcong hv ⊢
    have hs : τ 3 ≤ -1458 ∨ 1458 ≤ τ 3 := by omega
    rcases hs with hs | hs
    · nlinarith [sq_nonneg (τ 3 + 1458)]
    · nlinarith [sq_nonneg (τ 3 - 1458)]
  have h4 : (4 : ℤ) ≤ p := by have := hp.two_le; omega
  have hv0 : v ≠ 0 := fun hz => hn (by simp [hv, hz])
  have hv2 : 1 ≤ v^2 := by have := sq_pos_of_ne_zero hv0; omega
  calc
    4*(p : ℤ)^11 ≤ (p : ℤ)*p^11 := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = ((p : ℤ)^6)^2 := by ring
    _ ≤ (τ p)^2 := by rw [hv, mul_pow]; exact le_mul_of_one_le_right (sq_nonneg _) hv2

lemma nonzero_prime_power (rec : H2) (cong : H3) {p : ℕ} (hp : p.Prime)
    (hn : τ p ≠ 0) (n : ℕ) : τ (p^n) ≠ 0 := by
  by_cases h23 : p = 23
  · subst p
    intro hz
    have h := tau_pow_23 n
    rw [hz] at h
    exact (by decide : (0 : ZMod 23) ≠ 1) (by simpa only [Int.cast_zero] using h)
  let f (k : ℕ) := τ (p^k)
  have h0 : f 0 = 1 := by simp [f, τ_one]
  have h1 : f 1 = τ p := by simp [f]
  by_cases h6 : (p : ℤ)^6 ∣ τ p
  · exact large_trace f (τ p) ((p : ℤ)^11) (by exact_mod_cast pow_pos hp.pos 11)
      (high_valuation hp (cong p hp) hn h6) h0 h1 (rec p hp h23) n
  obtain ⟨k, hk, u, ha, hu⟩ := remove_prime_factors p (τ p) 6 h6
  have hsplit : (p : ℤ)^11 = ((p : ℤ)^k)^2 * (p * (p : ℤ)^(10-2*k)) := by
    rw [← pow_succ', ← pow_mul, ← pow_add]
    congr 1
    omega
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨t, ht, hpt⟩ := scaled_terms f p ((p : ℤ)^k) u ((p : ℤ)^(10-2*k)) hprime hu h0
    (h1.trans ha) (fun m => by simpa only [f, ← ha, ← hsplit] using rec p hp h23 m) n
  change f n ≠ 0
  rw [ht]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))
    (fun hz => hpt (hz ▸ dvd_zero _))
end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1
end

-- BEGIN RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1
section

-- Reduction RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1 of step RamanujanTau.lehmer_ramanujan_tau.R1.H4
-- Credit: @prathameshnium

/-!
# Lehmer's residual primes: a kernel-checkable initial range, and the open rest

`H4` asks that `τ p ≠ 0` for every prime `p ≥ 5527` with `p ≡ 690 (mod 691)` whose mod 23 test
vanishes. This splits it at `62189`.

* `H1`: the primes `p ≤ 62189`. Eight primes qualify: 5527, 8291, 12437, 30403, 37313, 42841,
  58043 and 62189. A finite statement, which a kernel-checked evaluation of the Euler product can
  settle.
* `H2`: the primes `p > 62189`. This stays open.
-/

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1

open PowerSeries PowerSeries.WithPiTopology RamanujanTau

/-- The finite range. -/
def H1 : Prop :=
  let w := fun m : ℕ =>
      let t := (Nat.sqrt (24*m+1)+1)/6
      if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23)^t else 0
  ∀ p : ℕ, p.Prime → 5527 ≤ p → p ≤ 62189 → p % 691 = 690 →
    (∑ j ∈ Finset.range ((p-1)/23+1), w j * w (p-1-23*j)) = 0 → τ p ≠ 0

/-- The open part. -/
def H2 : Prop :=
  let w := fun m : ℕ =>
      let t := (Nat.sqrt (24*m+1)+1)/6
      if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23)^t else 0
  ∀ p : ℕ, p.Prime → 62189 < p → p % 691 = 690 →
    (∑ j ∈ Finset.range ((p-1)/23+1), w j * w (p-1-23*j)) = 0 → τ p ≠ 0
end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1
end
-- STEP RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H1
example : OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1.H1 := by
  unfold OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H1
-- END RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1

-- BEGIN RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1
section

-- Reduction RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1 of step RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2
-- Credit: @prathameshnium

/-!
# Lehmer's residual primes: a second kernel-checkable range, and the open rest

`H2` of `RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1` asks that `τ p ≠ 0` for every prime
`p > 62189` with `p ≡ 690 (mod 691)` whose mod 23 test vanishes. This splits it at `125000`.

* `H1`: the primes `62189 < p ≤ 125000`. A finite statement, which the same kernel-checked
  Kronecker evaluation of the Euler product that settled `R1.H4.R1.H1` can settle.
* `H2`: the primes `p > 125000`. This stays open.
-/

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1

open PowerSeries PowerSeries.WithPiTopology RamanujanTau

/-- The finite range. -/
def H1 : Prop :=
  let w := fun m : ℕ =>
      let t := (Nat.sqrt (24*m+1)+1)/6
      if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23)^t else 0
  ∀ p : ℕ, p.Prime → 62189 < p → p ≤ 125000 → p % 691 = 690 →
    (∑ j ∈ Finset.range ((p-1)/23+1), w j * w (p-1-23*j)) = 0 → τ p ≠ 0

/-- The open part. -/
def H2 : Prop :=
  let w := fun m : ℕ =>
      let t := (Nat.sqrt (24*m+1)+1)/6
      if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23)^t else 0
  ∀ p : ℕ, p.Prime → 125000 < p → p % 691 = 690 →
    (∑ j ∈ Finset.range ((p-1)/23+1), w j * w (p-1-23*j)) = 0 → τ p ≠ 0
end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1
end
-- STEP RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H1
example : OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H1
-- END RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1

-- BEGIN RamanujanTau.ramanujan_petersson.R1
section

/-! Compare the two discriminants and apply the complex triangle inequality. -/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1

open RamanujanTau UpperHalfPlane

/-- The formal Euler product gives the coefficients of the analytic discriminant. -/
def H1 : Prop :=
  ∀ n : ℕ, (τ n : ℂ) = (qExpansion 1 ModularForm.discriminant).coeff n

/-- The two Frobenius roots of the local polynomial have weight eleven. -/
def H2 : Prop :=
  ∀ p : ℕ, Prime p → ∃ α β : ℂ,
    (qExpansion 1 ModularForm.discriminant).coeff p = α + β ∧
    α * β = (p : ℂ) ^ 11 ∧
    ‖α‖ = (p : ℝ) ^ ((11 : ℝ) / 2) ∧ ‖β‖ = (p : ℝ) ^ ((11 : ℝ) / 2)
end OMA.R_RamanujanTau_ramanujan_petersson_R1
end
-- STEP RamanujanTau.ramanujan_petersson.R1.H1
example : OMA.R_RamanujanTau_ramanujan_petersson_R1.H1 := by
  unfold OMA.R_RamanujanTau_ramanujan_petersson_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RamanujanTau.ramanujan_petersson.R1.H1
-- END RamanujanTau.ramanujan_petersson.R1

-- BEGIN RamseyNumbers.ramsey_number_three_eight.R1
section

open RamseyNumbers SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R1

-- A clique search branches on its least vertex, retaining only larger neighbours.
lemma exclude_search {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (cert : (Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
      (fun j rec vs => if vs.length < j+1 then false else vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
      k (List.finRange n)) = false) : G.CliqueFree k := by
  let search := Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
    (fun j rec vs => if vs.length < j+1 then false else vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
  have found (j : ℕ) (vs : List (Fin n)) (s : Finset (Fin n)) (hs : G.IsNClique j s)
      (hsub : ∀ x ∈ s, x ∈ vs) : search j vs = true := by
    induction j generalizing vs s with
    | zero => rfl
    | succ j ih =>
      have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; omega)
      let v := s.min' hne
      have hv : v ∈ s := s.min'_mem hne
      have hlen : s.card ≤ vs.length :=
        (Finset.card_le_card (show s ⊆ vs.toFinset from fun x hx => List.mem_toFinset.mpr (hsub x hx))).trans
          (List.toFinset_card_le vs)
      have enough : ¬ vs.length < j+1 := by rw [hs.card_eq] at hlen; omega
      change (if vs.length < j+1 then false else vs.any _) = true
      rw [if_neg enough]
      apply List.any_eq_true.mpr
      refine ⟨v, hsub v hv, ih _ (s.erase v) (hs.erase_of_mem hv) ?_⟩
      intro w hw
      obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
      exact List.mem_filter.mpr ⟨hsub w hw, decide_eq_true
        ⟨lt_of_le_of_ne (s.min'_le _ hw) hne.symm, hs.isClique hv hw hne.symm⟩⟩
  intro s hs
  have yes := found k (List.finRange n) s hs (by simp)
  change search k (List.finRange n) = false at cert
  simp_all

-- Data from McKay's combinatorial data collection (CC BY 4.0), r38_27.g6.gz,
-- first graph of the Brinkmann--Goedgebeur enumeration, recoded as binary masks.
-- The size pruning and mask representation follow VinnyMo's proof in PR 1435.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma twentyseven_fails : ¬ IsGraphRamsey 27 3 8 := by
  let rows : Array ℕ := #[0x4486410, 0x31494, 0x48e042, 0x9094a0, 0x208923, 0x464058, 0x4101524, 0x604090a, 0xc100d0, 0x442d800, 0x204084b, 0x1082690, 0x208224a, 0x231805, 0x2210225, 0x205021c, 0x110e102, 0x2902222, 0x12884a0, 0x941805, 0x6b0048, 0x4946010, 0x1100325, 0x12a0108, 0x6c50800, 0x102d480, 0x12002c1]
  let G : SimpleGraph (Fin 27) :=
    { Adj := fun u v => u ≠ v ∧ rows[min u.val v.val]!.testBit (max u.val v.val) = true
      symm := ⟨fun {u v} h => ⟨h.1.symm, by simpa only [min_comm v.val u.val, max_comm v.val u.val] using h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  let : DecidableRel G.Adj := fun u v => inferInstanceAs
    (Decidable (u ≠ v ∧ rows[min u.val v.val]!.testBit (max u.val v.val) = true))
  intro h
  exact h G ⟨exclude_search G 3 (by dsimp +zetaDelta only; decide +kernel), exclude_search Gᶜ 8 (by dsimp +zetaDelta only; decide +kernel)⟩

-- With no triangle and no independent k-set, each vertex has fewer than k neighbours.
lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

-- An independent k-set among non-neighbours extends to an independent (k+1)-set.
lemma nonneighbors_lt {n k m : ℕ} (hr : IsGraphRamsey m 3 k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n) : Gᶜ.degree v < m := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := Gᶜ.neighborFinset v) (by simpa using h)
  have hv (i : Fin m) : Gᶜ.Adj v (f i) :=
    (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  apply hr H
  refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
  intro t ht
  have hs : Gᶜ.IsNClique k (t.map f) := by
    refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => hxy (congrArg f he)))
  apply hc _ (hs.insert (a := v) ?_)
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  exact hv i

-- The smaller Ramsey bound forces a candidate neighbourhood to have size at least five.
def H1 : Prop := IsGraphRamsey 23 3 7

-- On 27 vertices no independent set of size five through seven meets every independent seven-set.
def H2 : Prop :=
  ∀ (H : SimpleGraph (Fin 27)), H.CliqueFree 3 → Hᶜ.CliqueFree 8 →
    ∀ T : Finset (Fin 27), Hᶜ.IsClique T → 5 ≤ T.card → T.card ≤ 7 →
    ∃ S : Finset (Fin 27), Hᶜ.IsNClique 7 S ∧ Disjoint S T
end OMA.R_RamseyNumbers_ramsey_number_three_eight_R1
end
-- STEP RamseyNumbers.ramsey_number_three_eight.R1.H1
example : OMA.R_RamseyNumbers_ramsey_number_three_eight_R1.H1 := by
  unfold OMA.R_RamseyNumbers_ramsey_number_three_eight_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RamseyNumbers.ramsey_number_three_eight.R1.H1
-- END RamseyNumbers.ramsey_number_three_eight.R1

-- BEGIN RamseyNumbers.ramsey_number_three_nine.R1
section

namespace OMA.R_RamseyNumbers_ramsey_number_three_nine_R1

open RamseyNumbers SimpleGraph

-- Kalbfleisch's circulant on 35 vertices supplies the lower witness.
def H1 : Prop := ∃ G : SimpleGraph (Fin 35), G.CliqueFree 3 ∧ Gᶜ.CliqueFree 9

-- The Goedgebeur--Radziszowski classification implies this minimum-degree bound.
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 35)) [DecidableRel G.Adj],
    G.CliqueFree 3 → Gᶜ.CliqueFree 9 → ∀ v, 8 ≤ G.degree v
end OMA.R_RamseyNumbers_ramsey_number_three_nine_R1
end
-- STEP RamseyNumbers.ramsey_number_three_nine.R1.H1
example : OMA.R_RamseyNumbers_ramsey_number_three_nine_R1.H1 := by
  unfold OMA.R_RamseyNumbers_ramsey_number_three_nine_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RamseyNumbers.ramsey_number_three_nine.R1.H1
-- END RamseyNumbers.ramsey_number_three_nine.R1

-- BEGIN RamseyNumbers.ramsey_number_three_seven.R1
section

open RamseyNumbers SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_three_seven_R1

-- A clique search branches on its least vertex, retaining only larger neighbours.
lemma exclude_search {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (cert : (Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
      (fun _ rec vs => vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
      k (List.finRange n)) = false) : G.CliqueFree k := by
  let search := Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
    (fun _ rec vs => vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
  have found (j : ℕ) (vs : List (Fin n)) (s : Finset (Fin n)) (hs : G.IsNClique j s)
      (hsub : ∀ x ∈ s, x ∈ vs) : search j vs = true := by
    induction j generalizing vs s with
    | zero => rfl
    | succ j ih =>
      have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; omega)
      let v := s.min' hne
      have hv : v ∈ s := s.min'_mem hne
      change (vs.any _) = true
      apply List.any_eq_true.mpr
      refine ⟨v, hsub v hv, ih _ (s.erase v) (hs.erase_of_mem hv) ?_⟩
      intro w hw
      obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
      exact List.mem_filter.mpr ⟨hsub w hw, decide_eq_true
        ⟨lt_of_le_of_ne (s.min'_le _ hw) hne.symm, hs.isClique hv hw hne.symm⟩⟩
  intro s hs
  have yes := found k (List.finRange n) s hs (by simp)
  change search k (List.finRange n) = false at cert
  simp_all

-- First 22-vertex graph in Brendan McKay's collection of Ramsey(3,7) graphs.
-- The table lists each vertex's larger neighbours.
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
lemma twentytwo_fails : ¬ IsGraphRamsey 22 3 7 := by
  let edge (i j : ℕ) : Bool :=
    match i with
    | 0 => j == 11 || j == 12 || j == 15 || j == 17 || j == 21
    | 1 => j == 10 || j == 13 || j == 14 || j == 20 || j == 21
    | 2 => j == 9 || j == 16 || j == 17 || j == 18 || j == 19
    | 3 => j == 8 || j == 16 || j == 18 || j == 19 || j == 20
    | 4 => j == 7 || j == 11 || j == 13 || j == 17 || j == 19 || j == 21
    | 5 => j == 6 || j == 10 || j == 12 || j == 18 || j == 19 || j == 21
    | 6 => j == 13 || j == 14 || j == 15 || j == 16 || j == 20
    | 7 => j == 12 || j == 14 || j == 15 || j == 18 || j == 20
    | 8 => j == 9 || j == 13 || j == 14 || j == 17 || j == 21
    | 9 => j == 11 || j == 12 || j == 15 || j == 20
    | 10 => j == 11 || j == 15 || j == 16 || j == 17
    | 11 => j == 14 || j == 18
    | 12 => j == 13 || j == 16
    | 13 => j == 18
    | 14 => j == 19
    | 15 => j == 19
    | 16 => j == 21
    | 17 => j == 20
    | _ => false
  let G : SimpleGraph (Fin 22) :=
    { Adj := fun u v => u ≠ v ∧ edge (min u.val v.val) (max u.val v.val) = true
      symm := ⟨fun {u v} h => ⟨h.1.symm, by simpa only [min_comm v.val u.val, max_comm v.val u.val] using h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  let : DecidableRel G.Adj := fun u v =>
    inferInstanceAs (Decidable (u ≠ v ∧ edge (min u.val v.val) (max u.val v.val) = true))
  intro h
  apply h G
  constructor
  · exact exclude_search G 3 (by rfl)
  · exact exclude_search Gᶜ 7 (by rfl)

-- With no triangle and no independent k-set, each vertex has fewer than k neighbours.
lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

-- An independent k-set among non-neighbours extends to an independent (k+1)-set.
lemma nonneighbors_lt {n k m : ℕ} (hr : IsGraphRamsey m 3 k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n) : Gᶜ.degree v < m := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := Gᶜ.neighborFinset v) (by simpa using h)
  have hv (i : Fin m) : Gᶜ.Adj v (f i) :=
    (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  apply hr H
  refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
  intro t ht
  have hs : Gᶜ.IsNClique k (t.map f) := by
    refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => hxy (congrArg f he)))
  apply hc _ (hs.insert (a := v) ?_)
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  exact hv i

-- The smaller Ramsey upper bound controls the number of non-neighbours.
def H1 : Prop := IsGraphRamsey 18 3 6

-- Only triangle-free graphs of degrees five and six with a degree-six vertex remain.
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ v, G.degree v = 5 ∨ G.degree v = 6) → (∃ v, G.degree v = 6) → ¬ Gᶜ.CliqueFree 7
end OMA.R_RamseyNumbers_ramsey_number_three_seven_R1
end
-- STEP RamseyNumbers.ramsey_number_three_seven.R1.H1
example : OMA.R_RamseyNumbers_ramsey_number_three_seven_R1.H1 := by
  unfold OMA.R_RamseyNumbers_ramsey_number_three_seven_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RamseyNumbers.ramsey_number_three_seven.R1.H1
-- STEP RamseyNumbers.ramsey_number_three_seven.R1.H2
example : OMA.R_RamseyNumbers_ramsey_number_three_seven_R1.H2 := by
  unfold OMA.R_RamseyNumbers_ramsey_number_three_seven_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RamseyNumbers.ramsey_number_three_seven.R1.H2
-- END RamseyNumbers.ramsey_number_three_seven.R1

-- BEGIN RamseyNumbers.ramsey_number_three_six.R1
section

/-!
# A reduction of R(3,6) = 18

The lower witness is the first graph from Brendan McKay’s Ramsey(3,6) collection.
The upper-bound split follows the regularity step of Cariolaro’s proof.
For an earlier full Lean formalisation, see zariuq/ai-agents, lean-projects/ramsey36.
The smaller Ramsey upper bounds reuse TheWaler’s previously checked proofs.
-/

open RamseyNumbers SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_three_six_R1

-- A clique search branches on its least vertex, retaining only larger neighbours.
lemma exclude_search {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (cert : (Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
      (fun _ rec vs => vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
      k (List.finRange n)) = false) : G.CliqueFree k := by
  let search := Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
    (fun _ rec vs => vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
  have found (j : ℕ) (vs : List (Fin n)) (s : Finset (Fin n)) (hs : G.IsNClique j s)
      (hsub : ∀ x ∈ s, x ∈ vs) : search j vs = true := by
    induction j generalizing vs s with
    | zero => rfl
    | succ j ih =>
      have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; omega)
      let v := s.min' hne
      have hv : v ∈ s := s.min'_mem hne
      change (vs.any _) = true
      apply List.any_eq_true.mpr
      refine ⟨v, hsub v hv, ih _ (s.erase v) (hs.erase_of_mem hv) ?_⟩
      intro w hw
      obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
      exact List.mem_filter.mpr ⟨hsub w hw, decide_eq_true
        ⟨lt_of_le_of_ne (s.min'_le _ hw) hne.symm, hs.isClique hv hw hne.symm⟩⟩
  intro s hs
  have yes := found k (List.finRange n) s hs (by simp)
  change search k (List.finRange n) = false at cert
  simp_all

-- First 17-vertex graph in Brendan McKay's collection of Ramsey(3,6) graphs.
-- The table lists each vertex's larger neighbours.
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
lemma seventeen_fails : ¬ IsGraphRamsey 17 3 6 := by
  let edge (i j : ℕ) : Bool :=
    match i with
    | 0 => j == 9 || j == 14 || j == 15 || j == 16
    | 1 => j == 7 || j == 11 || j == 13 || j == 16
    | 2 => j == 8 || j == 10 || j == 12 || j == 15
    | 3 => j == 6 || j == 8 || j == 13 || j == 15 || j == 16
    | 4 => j == 5 || j == 7 || j == 12 || j == 14 || j == 16
    | 5 => j == 9 || j == 10 || j == 11 || j == 13
    | 6 => j == 10 || j == 11 || j == 12 || j == 14
    | 7 => j == 9 || j == 10 || j == 15
    | 8 => j == 9 || j == 11 || j == 14
    | 9 => j == 12
    | 10 => j == 16
    | 11 => j == 15
    | 12 => j == 13
    | 13 => j == 14
    | _ => false
  let G : SimpleGraph (Fin 17) :=
    { Adj := fun u v => u ≠ v ∧ edge (min u.val v.val) (max u.val v.val) = true
      symm := ⟨fun {u v} h => ⟨h.1.symm, by simpa only [min_comm v.val u.val, max_comm v.val u.val] using h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  let : DecidableRel G.Adj := fun u v =>
    inferInstanceAs (Decidable (u ≠ v ∧ edge (min u.val v.val) (max u.val v.val) = true))
  intro h
  apply h G
  constructor
  · exact exclude_search G 3 (by rfl)
  · exact exclude_search Gᶜ 6 (by rfl)

-- With no triangle and no independent k-set, each vertex has fewer than k neighbours.
lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

-- An independent k-set among non-neighbours extends to an independent (k+1)-set.
lemma nonneighbors_lt {n k m : ℕ} (hr : IsGraphRamsey m 3 k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n) : Gᶜ.degree v < m := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := Gᶜ.neighborFinset v) (by simpa using h)
  have hv (i : Fin m) : Gᶜ.Adj v (f i) :=
    (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  apply hr H
  refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
  intro t ht
  have hs : Gᶜ.IsNClique k (t.map f) := by
    refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => hxy (congrArg f he)))
  apply hc _ (hs.insert (a := v) ?_)
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  exact hv i

lemma six_works : IsGraphRamsey 6 3 3 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := degree_lt Gᶜ hc (by simpa using hG : Gᶜᶜ.CliqueFree 3) 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

lemma nine_works : IsGraphRamsey 9 3 4 := by
  classical
  rintro G ⟨hG, hc⟩
  have hdegree (v : Fin 9) : G.degree v = 3 := by
    have hd := degree_lt G hG hc v
    have hdc := nonneighbors_lt six_works G hG hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega

lemma fourteen_works : IsGraphRamsey 14 3 5 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := nonneighbors_lt nine_works G hG hc 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

-- This split mirrors the regularity step in Cariolaro’s upper-bound proof.
-- In the degree-four case only degrees four and five can occur.
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ v, G.degree v = 4 ∨ G.degree v = 5) → (∃ v, G.degree v = 4) → ¬ Gᶜ.CliqueFree 6

-- The remaining case is a 5-regular triangle-free graph.
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ v, G.degree v = 5) → ¬ Gᶜ.CliqueFree 6
end OMA.R_RamseyNumbers_ramsey_number_three_six_R1
end
-- STEP RamseyNumbers.ramsey_number_three_six.R1.H1
example : OMA.R_RamseyNumbers_ramsey_number_three_six_R1.H1 := by
  unfold OMA.R_RamseyNumbers_ramsey_number_three_six_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RamseyNumbers.ramsey_number_three_six.R1.H1
-- STEP RamseyNumbers.ramsey_number_three_six.R1.H2
example : OMA.R_RamseyNumbers_ramsey_number_three_six_R1.H2 := by
  unfold OMA.R_RamseyNumbers_ramsey_number_three_six_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RamseyNumbers.ramsey_number_three_six.R1.H2
-- END RamseyNumbers.ramsey_number_three_six.R1

-- BEGIN ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1
section

-- Reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1 of Reed's omega, delta and chi conjecture
-- Credit: @marcusbuffett

/-!
# Reed's conjecture for arbitrary graphs: the greedy slice, and the open rest

Reed's conjecture says `2 * χ(G) ≤ ω(G) + Δ(G) + 2`, here for every simple graph on an arbitrary
(possibly infinite) vertex type, with `ℕ∞`-valued clique number and maximum degree.

* `H1` (classical, provable): graphs with `Δ(G) ≤ ω(G)`. If `Δ(G)` is infinite the bound is
  trivial; otherwise the transfinite greedy colouring along a well-order of the vertices uses at
  most `Δ(G) + 1` colours (each vertex sees at most `Δ(G)` earlier neighbours), so
  `2 * χ ≤ 2 * Δ + 2 ≤ ω + Δ + 2`. This covers every graph with `Δ(G) ≤ 2` that has an edge.
* `H2` (open): graphs with `ω(G) < Δ(G)`, which contains the open case `Δ = 6, ω = 2`.

This is the classical case of the conjecture, not progress on it.
-/

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1

/-- Classical: the conjecture for graphs whose maximum degree is at most their clique number. -/
def H1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), G.emaxDegree ≤ G.ecliqueNum →
    2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2

/-- Open: the conjecture for graphs whose clique number is below their maximum degree. -/
def H2 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), G.ecliqueNum < G.emaxDegree →
    2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2
end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1
end
-- STEP ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H1
example : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1.H1 := by
  unfold OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H1
-- END ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1

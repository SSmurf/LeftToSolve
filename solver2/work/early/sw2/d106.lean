import Mathlib
import FormalConjectures.ErdosProblems.«373»
import FormalConjectures.ErdosProblems.«375»
import FormalConjectures.ErdosProblems.«377»
import FormalConjectures.ErdosProblems.«382»
import FormalConjectures.ErdosProblems.«383»
import FormalConjectures.ErdosProblems.«390»
import FormalConjectures.ErdosProblems.«393»
import FormalConjectures.ErdosProblems.«39»
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial
set_option maxHeartbeats 40000

-- BEGIN Erdos373.erdos_373.variants.maximal_solution.R1
section

-- Reduction Erdos373.erdos_373.variants.maximal_solution.R1 of Erdős Problem 373 — maximal solution
-- Credit: @Andyi955
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a conjunction: one concrete solution belongs to S, and no solution of S has a
-- larger first coordinate. The two halves are independent: the first is a finite check on
-- 16! = 14! * 5! * 2!, the second is Hickerson's conjecture itself.

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1

open Erdos373

/-- The concrete identity `16! = 14! * 5! * 2!` with its side conditions: this is the solution
Hickerson conjectures to be the largest. -/
def H1 : Prop := (16, [14, 5, 2]) ∈ Erdos373.S

/-- Hickerson's conjecture proper: every solution of `n! = a₁! ··· aₖ!` with `a₁ ≥ … ≥ aₖ` and
`n - 1 > a₁` has `n ≤ 16`. -/
def H2 : Prop := ∀ s ∈ Erdos373.S, s.fst ≤ 16
end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1
end
-- STEP Erdos373.erdos_373.variants.maximal_solution.R1.H1
example : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1.H1 := by
  unfold OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos373.erdos_373.variants.maximal_solution.R1.H1
-- END Erdos373.erdos_373.variants.maximal_solution.R1

-- BEGIN Erdos375.erdos_375.variants.log.R1
section

/-! Ramachandra, Shorey and Tijdeman, J. Reine Angew. Math. 273 (1975),
109–124. A minimal obstruction to Hall's theorem has only primes smaller
than the block length (their Lemmas 2–3). Section 2 produces a very small
linear form in two logarithms from such an obstruction. Section 3 bounds
this linear form from below. We separate the scalar choice of the parameter
in the latter bound and absorb all finite endpoints. -/
namespace OMA.R_Erdos375_erdos_375_variants_log_R1

open Finset Filter Real

/-- The two-logarithm configuration from the combinatorial argument of
section 2, with the height scale allowed to be an arbitrarily small power. -/
def H1 : Prop := ∀ b : ℝ, 0 < b → ∀ S₀ : ℝ, ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
  ∀ k : ℕ, (k:ℝ) < c*(log n/log (log n))^3 →
  ∀ J : Finset (Fin k),
  let P := J.biUnion (fun i => (n+i.val+1).primeFactors)
  P.card < J.card → (∀ p ∈ P, p < k) →
  ∃ (S : ℝ) (u v : ℚ) (m : ℤ), S₀ ≤ S ∧ S ≤ (n:ℝ)^b ∧ 0 < u ∧ 0 < v ∧
    (u.num.natAbs+u.den:ℕ) ≤ (log S)^16 ∧ ((v.num.natAbs+v.den:ℕ):ℝ) ≤ S ∧
    2*log S/log (log S) ≤ |(m:ℝ)| ∧ |(m:ℝ)| ≤ (log S)^16 ∧
    |log (v:ℝ)| ≤ (log S)^(3/4:ℝ) ∧
    0 < |(m:ℝ)*log (u:ℝ)-log (v:ℝ)| ∧ |(m:ℝ)*log (u:ℝ)-log (v:ℝ)| < (n:ℝ)^(-(1/2:ℝ))

/-- The two-logarithm theorem of section 3, with height exponents A=B=16. -/
def H2 : Prop := ∃ D > (0:ℝ), ∀ S : ℝ, 27 < S → ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
  ∀ (u v : ℚ) (m : ℤ), 0 < u → 0 < v →
  ((u.num.natAbs+u.den:ℕ):ℝ) ≤ (log S)^16 → ((v.num.natAbs+v.den:ℕ):ℝ) ≤ S →
  2*log S/log (log S) ≤ |(m:ℝ)| → |(m:ℝ)| ≤ (log S)^16 →
  |log (v:ℝ)| ≤ log S/log (log S)*exp (-(log (log S))^z) →
  0 < |(m:ℝ)*log (u:ℝ)-log (v:ℝ)| →
  exp (-D*log S*(log (log S))^(4-4*z)) ≤ |(m:ℝ)*log (u:ℝ)-log (v:ℝ)|

/-- An elementary choice of the free exponent in the logarithm estimate. -/
def H3 : Prop := ∃ K > (0:ℝ), ∀ᶠ S : ℝ in atTop, ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧
  (log S)^(3/4:ℝ) ≤ log S/log (log S)*exp (-(log (log S))^z) ∧
  (log (log S))^(4-4*z) ≤ K

lemma minimal_family {n k : ℕ}
    (bad : ¬ ∃ p : Fin k → ℕ, Function.Injective p ∧ ∀ i, p i ∈ (n+i.val+1).primeFactors) :
    ∃ J : Finset (Fin k), let P := J.biUnion (fun i => (n+i.val+1).primeFactors)
      P.card < J.card ∧ ∀ p ∈ P, p < k := by
  classical
  let F (i : Fin k) := (n+i.val+1).primeFactors
  have hh : ¬ ∀ s : Finset (Fin k), s.card ≤ (s.biUnion F).card :=
    fun h => bad ((all_card_le_biUnion_card_iff_exists_injective F).mp h)
  push_neg at hh
  let fam := univ.filter fun s : Finset (Fin k) => (s.biUnion F).card < s.card
  have non : fam.Nonempty := by
    obtain ⟨s,hs⟩ := hh
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨J,hJ,least⟩ := exists_min_image fam card non
  have defic : (J.biUnion F).card < J.card := (mem_filter.mp hJ).2
  refine ⟨J,defic,?_⟩
  intro p hp
  change p ∈ J.biUnion F at hp
  obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hp
  by_contra! large
  have unique (j : Fin k) (h : p ∈ F j) : i=j := by
    have di : p ∣ n+i.val+1 := Nat.dvd_of_mem_primeFactors hpi
    have dj : p ∣ n+j.val+1 := Nat.dvd_of_mem_primeFactors h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt|he|hgt
    · have d : p ∣ j.val-i.val := by convert Nat.dvd_sub dj di using 1 <;> omega
      have := Nat.le_of_dvd (show 0 < (j.val-i.val : ℕ) by omega) d
      omega
    · exact he
    · have d : p ∣ i.val-j.val := by convert Nat.dvd_sub di dj using 1 <;> omega
      have := Nat.le_of_dvd (show 0 < (i.val-j.val : ℕ) by omega) d
      omega
  let J' := J.erase i
  have sub : J'.biUnion F ⊆ (J.biUnion F).erase p := by
    intro q hq
    obtain ⟨j,hj,hq⟩ := mem_biUnion.mp hq
    obtain ⟨ne,jm⟩ := mem_erase.mp hj
    exact mem_erase.mpr ⟨fun e => ne ((unique j (e ▸ hq)).symm),mem_biUnion.mpr ⟨j,jm,hq⟩⟩
  have cl := card_le_card sub
  have pin : p ∈ J.biUnion F := mem_biUnion.mpr ⟨i,hi,hpi⟩
  rw [card_erase_of_mem pin] at cl
  have cj : J'.card = J.card-1 := card_erase_of_mem hi
  have jpos := card_pos.mpr (show J.Nonempty from ⟨i,hi⟩)
  have ppos := card_pos.mpr (show (J.biUnion F).Nonempty from ⟨p,pin⟩)
  have sm : J' ∈ fam := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have := least J' sm
  omega
end 2,
end OMA.R_Erdos375_erdos_375_variants_log_R1
end
-- STEP Erdos375.erdos_375.variants.log.R1.H1
example : OMA.R_Erdos375_erdos_375_variants_log_R1.H1 := by
  unfold OMA.R_Erdos375_erdos_375_variants_log_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos375.erdos_375.variants.log.R1.H1
-- STEP Erdos375.erdos_375.variants.log.R1.H2
example : OMA.R_Erdos375_erdos_375_variants_log_R1.H2 := by
  unfold OMA.R_Erdos375_erdos_375_variants_log_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos375.erdos_375.variants.log.R1.H2
-- STEP Erdos375.erdos_375.variants.log.R1.H3
example : OMA.R_Erdos375_erdos_375_variants_log_R1.H3 := by
  unfold OMA.R_Erdos375_erdos_375_variants_log_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos375.erdos_375.variants.log.R1.H3
-- END Erdos375.erdos_375.variants.log.R1

-- BEGIN Erdos377.erdos_377.R1
section

-- Reduction Erdos377.erdos_377.R1 of Erdős Problem 377
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Primorial Reduction of Erdős Problem 377

Reduces Erdős Problem 377 (`∃ C > (0 : ℝ), ∀ n : ℕ, sumInvPrimesNotDvdCentralBinom n ≤ C`) into
two exact, lossless components:
1. `H1`: **Filter-Simplification & Cleared-Denominator Primorial Bridge** — simplifies the
   conditional sum `∑ p ∈ Icc 1 n with p.Prime, if p ∣ n.centralBinom then 0 else 1 / p` to the
   filtered prime set `S n = (Finset.Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom)`,
   proves positivity of `P n = ∏ p ∈ S n, p` and `p ∣ P n` for every `p ∈ S n`, and divides the
   pure-`ℕ` inequality `∑ p ∈ S n, (P n / p) ≤ K * P n` by `P n` to obtain a uniform positive real
   bound `C = max K 1`.
2. `H2`: **Pure-`ℕ` Cleared-Denominator Non-Dividing Prime-Sum Core** — eliminates `ℝ`, division,
   conditional `if-then-else`, and `sumInvPrimesNotDvdCentralBinom` completely: there exists
   `K : ℕ` such that for every `n : ℕ`, with `S = (Finset.Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom)`
   and `P = ∏ p ∈ S, p`, we have `∑ p ∈ S, (P / p) ≤ K * P`.
-/

namespace OMA.R_Erdos377_erdos_377_R1

/-- Filter-simplification and cleared-denominator primorial bridge: a uniform pure-`ℕ` cleared-denominator
bound on primes `p ≤ n` not dividing `n.centralBinom` implies `Erdos377.erdos_377`. -/
def H1 : Prop :=
  (∃ K : ℕ, ∀ n : ℕ,
    let S := (Finset.Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom)
    let P := ∏ p ∈ S, p
    ∑ p ∈ S, (P / p) ≤ K * P) →
  ∃ C > (0 : ℝ), ∀ n : ℕ, Erdos377.sumInvPrimesNotDvdCentralBinom n ≤ C

/-- Pure-`ℕ` cleared-denominator non-dividing prime-sum core: there exists `K : ℕ` such that for
every `n : ℕ`, letting `S = {p ∈ [2, n] | p.Prime ∧ ¬ p ∣ n.centralBinom}` and `P = ∏ p ∈ S, p`,
we have `∑ p ∈ S, (P / p) ≤ K * P`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ,
    let S := (Finset.Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom)
    let P := ∏ p ∈ S, p
    ∑ p ∈ S, (P / p) ≤ K * P
end OMA.R_Erdos377_erdos_377_R1
end
-- STEP Erdos377.erdos_377.R1.H1
example : OMA.R_Erdos377_erdos_377_R1.H1 := by
  unfold OMA.R_Erdos377_erdos_377_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos377.erdos_377.R1.H1
-- END Erdos377.erdos_377.R1

-- BEGIN Erdos377.erdos_377.variants.ub.R1
section

/-! Kummer's criterion and a two-frequency trigonometric test for the reciprocal weight of
primes dividing a central binomial coefficient. -/

namespace OMA.Carry377
open Finset Real
open scoped BigOperators

/-- A carry in the units digit forces divisibility of the central binomial coefficient. -/
theorem units_carry {n p : ℕ} (hp : p.Prime) (h : p ≤ n % p + n % p) :
    p ∣ n.centralBinom := by
  apply Nat.dvd_of_factorization_pos
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp
    (show Nat.log p (n+n) < Nat.log p (n+n) + 2 by omega)]
  apply (Finset.card_pos.mpr ?_).ne'
  exact ⟨1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by decide, by omega⟩, by simpa using h⟩⟩


/-- A degree-two trigonometric minorant for the event that the units digit carries. -/
theorem minorant (n : ℕ) {p : ℕ} (hp : p.Prime) :
    1 - cos (2 * (2 * π * ((n % p : ℕ) : ℝ) / p)) - 2 * sin ((2 * π * ((n % p : ℕ) : ℝ) / p))
      ≤ if p ∣ n.centralBinom then (4 : ℝ) else 0 := by
  have hs := sin_le_one ((2 * π * ((n % p : ℕ) : ℝ) / p))
  have ht := neg_one_le_sin ((2 * π * ((n % p : ℕ) : ℝ) / p))
  have he := sin_sq_add_cos_sq ((2 * π * ((n % p : ℕ) : ℝ) / p))
  rw [cos_two_mul]
  split_ifs with hd
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ 1 + sin ((2 * π * ((n % p : ℕ) : ℝ) / p)))]
  · have low : n % p + n % p < p := lt_of_not_ge (fun h => hd (units_carry hp h))
    have castlow : ((n % p : ℕ) : ℝ) + (n % p : ℕ) < (p : ℝ) := by exact_mod_cast low
    have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have bound : (2 * π * ((n % p : ℕ) : ℝ) / p) ≤ π := by
      apply (div_le_iff₀ pp).2
      nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr castlow.le)]
    have sn := sin_nonneg_of_nonneg_of_le_pi (by positivity) bound
    nlinarith [mul_nonneg sn (sub_nonneg.mpr hs)]

/-- If the two reciprocal-prime Fourier modes are small on a band, a positive fraction
of its reciprocal weight consists of divisors. No assumptions on other prime bands. -/
theorem harmonic_loss (n : ℕ) (band : Finset ℕ) (hsub : band ⊆ n.primesLE) :
    4 * Erdos377.sumInvPrimesNotDvdCentralBinom n ≤
    4 * (∑ p ∈ n.primesLE, (1 : ℝ) / p) - (∑ p ∈ band, (1 : ℝ) / p) +
      (∑ p ∈ band, cos (2 * (2 * π * ((n % p : ℕ) : ℝ) / p)) / p) + 2 * (∑ p ∈ band, sin ((2 * π * ((n % p : ℕ) : ℝ) / p)) / p) := by
  classical
  let d (p : ℕ) : ℝ := if p ∣ n.centralBinom then (1 : ℝ) / p else 0
  have bound (p : ℕ) (hp : p ∈ band) :
      (1 : ℝ)/p - cos (2 * (2 * π * ((n % p : ℕ) : ℝ) / p))/p - 2 * (sin ((2 * π * ((n % p : ℕ) : ℝ) / p))/p) ≤ 4 * d p := by
    have prime := (Nat.mem_primesLE.mp (hsub hp)).2
    have q := div_le_div_of_nonneg_right (minorant n prime) (Nat.cast_nonneg p)
    by_cases hv : p ∣ n.centralBinom <;> simp only [d, hv, if_true, if_false, zero_div,
      mul_zero, sub_div, mul_div_assoc] at q ⊢
    · calc
        _ ≤ 4 / (p : ℝ) := q
        _ = _ := by ring
    · exact q
  have summed := sum_le_sum bound
  have extd : (∑ p ∈ band, d p) ≤ ∑ p ∈ n.primesLE, d p :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by dsimp [d]; split <;> positivity)
  have ex : ((Icc 1 n).filter Nat.Prime) = n.primesLE := by
    ext p
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩
  have split : Erdos377.sumInvPrimesNotDvdCentralBinom n + ∑ p ∈ n.primesLE, d p =
      ∑ p ∈ n.primesLE, (1 : ℝ) / p := by
    unfold Erdos377.sumInvPrimesNotDvdCentralBinom
    rw [ex, ← sum_add_distrib]
    exact sum_congr rfl (fun p _ => by by_cases hv : p ∣ n.centralBinom <;> simp [d,hv])
  simp only [sum_sub_distrib, ← mul_sum] at summed
  linarith only [summed,extd,split]

end OMA.Carry377

namespace OMA.R_Erdos377_erdos_377_variants_ub_R1
open Finset Real Filter
open scoped BigOperators Classical

/-- Mertens' estimate for reciprocal primes. -/
def H1 : Prop := ∃ C : ℝ, ∀ n : ℕ,
  |(∑ p ∈ n.primesLE, (1 : ℝ)/p) - log (log n)| ≤ C

/-- Two Fourier modes on the primes above exp((log n)^(9/10)), with reciprocal weights.
Only a one-sided bound on the indicated linear combination is needed. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  let B := n.primesLE.filter (fun (p : ℕ) => (9/10 : ℝ) * log (log n) < log (log p))
  let θ := fun (p : ℕ) => 2 * π * ((n % p : ℕ) : ℝ) / p
  (∑ p ∈ B, cos (2 * θ p) / p) + 2 * (∑ p ∈ B, sin (θ p) / p) ≤ log (log n) / 50
end OMA.R_Erdos377_erdos_377_variants_ub_R1
end
-- STEP Erdos377.erdos_377.variants.ub.R1.H1
example : OMA.R_Erdos377_erdos_377_variants_ub_R1.H1 := by
  unfold OMA.R_Erdos377_erdos_377_variants_ub_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos377.erdos_377.variants.ub.R1.H1
-- STEP Erdos377.erdos_377.variants.ub.R1.H2
example : OMA.R_Erdos377_erdos_377_variants_ub_R1.H2 := by
  unfold OMA.R_Erdos377_erdos_377_variants_ub_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos377.erdos_377.variants.ub.R1.H2
-- END Erdos377.erdos_377.variants.ub.R1

-- BEGIN Erdos382.erdos_382.parts.i.R1
section

-- Reduction Erdos382.erdos_382.parts.i.R1 of Erdős Problem 382 — i
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open Filter

namespace OMA.R_Erdos382_erdos_382_parts_i_R1

/-- Cramér-type prime gaps: for every positive exponent, eventually there is a prime in
(u, u + u^ε]. This is the hard open input, a conjecture on gaps between consecutive primes. -/
def H1 : Prop := ∀ ε > (0 : ℝ), ∀ᶠ u : ℕ in atTop,
  ∃ p : ℕ, p.Prime ∧ u < p ∧ (p : ℝ) ≤ (u : ℝ) + (u : ℝ) ^ ε

/-- Elementary cut: if the largest prime factor of the interval product occurs at least twice,
no prime can lie strictly between u and v. Equivalently every prime in (u, v] appears with
exponent exactly one in the product, so it cannot be the repeated largest prime. -/
def H2 : Prop := ∀ u v : ℕ, Erdos382.LargestPrimeRepeated u v →
  ∀ p : ℕ, p.Prime → u < p → p ≤ v → False
end OMA.R_Erdos382_erdos_382_parts_i_R1
end
-- STEP Erdos382.erdos_382.parts.i.R1.H2
example : OMA.R_Erdos382_erdos_382_parts_i_R1.H2 := by
  unfold OMA.R_Erdos382_erdos_382_parts_i_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos382.erdos_382.parts.i.R1.H2
-- END Erdos382.erdos_382.parts.i.R1

-- BEGIN Erdos382.erdos_382.parts.ii.R1
section

/-!
# Erdős Problem 382 (ii): split off the gaps up to 8

The question asks whether the gap `v - u` of a pair with `LargestPrimeRepeated u v` can be
arbitrarily large. A pair with gap `g` also witnesses every smaller `k`, so a single pair with
a large gap settles all smaller `k` at once.

A sieve for the largest prime factor up to `1.5 * 10^8` finds, for each gap, a first pair:
* gap 2: `[48, 50]` (largest prime 7, `49 = 7^2`), the example quoted in the module;
* gap 3: `[1680, 1683]` (41); gap 4: `[76725, 76729]` (277); gap 5: `[332925, 332930]` (577);
* gap 7: `[4541154, 4541161]` (2131); gap 6: `[7474752, 7474758]` (1367);
* gap 8: `[75047565, 75047573]`, around `8663^2 = 75047569`; every other integer of this
  interval has all its prime factors below 8663 (the largest is 7321).

So H1, the range `k ≤ 8`, is settled by the explicit pair `(75047565, 75047573)`, while H2,
`k ≥ 9`, is the open remainder (Cambie's heuristic suggests it is true).
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1

open Erdos382

/-- Gaps up to 8 are realised (by the pair `(75047565, 75047573)`). -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 8 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

/-- Every gap `k ≥ 9` is realised. -/
def H2 : Prop :=
  ∀ k : ℕ, 9 ≤ k → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u
end OMA.R_Erdos382_erdos_382_parts_ii_R1
end
-- STEP Erdos382.erdos_382.parts.ii.R1.H1
example : OMA.R_Erdos382_erdos_382_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos382_erdos_382_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos382.erdos_382.parts.ii.R1.H1
-- END Erdos382.erdos_382.parts.ii.R1

-- ANC R Erdos382.erdos_382.parts.ii.R1.H2.R1
section

/-!
# Erdős Problem 382 (ii), gaps at least 9: split off the gaps up to 12

H2 of `Erdos382.erdos_382.parts.ii.R1` asks for pairs with `LargestPrimeRepeated u v` and every gap `k ≥ 9`.
A pair with gap `g` witnesses every `k ≤ g`. A search over the windows around squares `p^2` of
primes (every other integer of the window must have all its prime factors below `p`) finds the
pair `[436502026483, 436502026495]` of gap 12: it contains `660683^2 = 436502026489`, and every other integer of the
interval has all its prime factors below `660683`. So H1, the gaps `9 ≤ k ≤ 12`, is settled by
this explicit pair, while H2, `k ≥ 13`, is the open remainder.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1

open Erdos382

/-- Gaps `9 ≤ k ≤ 12` are realised (by the pair `(436502026483, 436502026495)`). -/
def H1 : Prop :=
  ∀ k : ℕ, 9 ≤ k → k ≤ 12 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

/-- Every gap `k ≥ 13` is realised. -/
def H2 : Prop :=
  ∀ k : ℕ, 13 ≤ k → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u
end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1
end

-- BEGIN Erdos382.erdos_382.parts.ii.R1.H2.R1.H2.R1
section

/-!
# Erdős Problem 382 (ii), gaps at least 13: split off the gaps up to 15

H2 of `Erdos382.erdos_382.parts.ii.R1.H2.R1` asks for pairs with `LargestPrimeRepeated u v` and every gap `k ≥ 13`.
A pair with gap `g` witnesses every `k ≤ g`. A search over the windows around squares `p^2` of
primes (every other integer of the window must have all its prime factors below `p`) finds the
pair `[52629641927627, 52629641927642]` of gap 15: it contains `7254629^2 = 52629641927641`, and every other integer of the
interval has all its prime factors below `7254629`. So H1, the gaps `13 ≤ k ≤ 15`, is settled by
this explicit pair, while H2, `k ≥ 16`, is the open remainder.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1

open Erdos382

/-- Gaps `13 ≤ k ≤ 15` are realised (by the pair `(52629641927627, 52629641927642)`). -/
def H1 : Prop :=
  ∀ k : ℕ, 13 ≤ k → k ≤ 15 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

/-- Every gap `k ≥ 16` is realised. -/
def H2 : Prop :=
  ∀ k : ℕ, 16 ≤ k → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u
end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1
end
-- STEP Erdos382.erdos_382.parts.ii.R1.H2.R1.H2.R1.H1
example : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos382.erdos_382.parts.ii.R1.H2.R1.H2.R1.H1
-- END Erdos382.erdos_382.parts.ii.R1.H2.R1.H2.R1

-- BEGIN Erdos383.erdos_383.R1
section

-- Reduction Erdos383.erdos_383.R1 of Erdős Problem 383
-- Credit: @Oceanswave

/-!
# `maxPrimeFac`-Free & Product-Free Smooth-Shift Reduction of Erdős Problem 383

Reduces Erdős Problem 383
(`∀ k, {p : ℕ | p.Prime ∧ Nat.maxPrimeFac (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)) = p}.Infinite`)
into two exact, lossless components:
1. `H1`: **Base Case (`k = 0`), Product-Factorization & `maxPrimeFac`-Elimination Bridge** —
   resolves `k = 0` unconditionally for all primes `p` via `Nat.maxPrimeFac (p ^ 2) = p` and
   infinitude of primes, and for `k ≥ 1` proves that `p` divides `∏ i ∈ Icc 0 k, (p ^ 2 + i)`
   (via `i = 0`) while every prime divisor of the product divides some `p ^ 2 + i` (`0 ≤ i ≤ k`),
   so `Nat.maxPrimeFac (∏ i ∈ Icc 0 k, (p ^ 2 + i)) = p` follows from `∀ i ∈ Icc 1 k, ∀ q prime, q ∣ p ^ 2 + i → q ≤ p`.
2. `H2`: **Pure-`ℕ` `maxPrimeFac`-Free & Product-Free Prime-Shift Core (`k ≥ 1`)** — eliminates
   `k = 0`, `Nat.maxPrimeFac`, `∏`, and `Set.Infinite` completely: for every `k ≥ 1` and `N : ℕ`,
   there exists a prime `p ≥ N` such that every prime divisor `q` of `p ^ 2 + i` (`1 ≤ i ≤ k`)
   satisfies `q ≤ p`.
-/

namespace OMA.R_Erdos383_erdos_383_R1

/-- Base case (`k = 0`), product-factorization, and `maxPrimeFac`-elimination bridge: unbounded
primes `p` whose shifts `p ^ 2 + i` (`1 ≤ i ≤ k`) are `p`-smooth imply `Erdos383.erdos_383`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
    ∀ i ∈ Finset.Icc 1 k, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + i → q ≤ p) →
  ∀ k : ℕ, {p : ℕ | p.Prime ∧ Nat.maxPrimeFac (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)) = p}.Infinite

/-- Pure-`ℕ` `maxPrimeFac`-free and product-free prime-shift core (`k ≥ 1`): for every `k ≥ 1`
and `N : ℕ`, there exists a prime `p ≥ N` such that every prime `q ∣ p ^ 2 + i` for `1 ≤ i ≤ k`
satisfies `q ≤ p`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
    ∀ i ∈ Finset.Icc 1 k, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + i → q ≤ p
end OMA.R_Erdos383_erdos_383_R1
end
-- STEP Erdos383.erdos_383.R1.H1
example : OMA.R_Erdos383_erdos_383_R1.H1 := by
  unfold OMA.R_Erdos383_erdos_383_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos383.erdos_383.R1.H1
-- END Erdos383.erdos_383.R1

-- BEGIN Erdos39.erdos_39.R1
section

-- Reduction of Erdős Problem 39
-- Credit: @missionaryj

namespace OMA.R_Erdos39_erdos_39_R1

open Filter Asymptotics

-- One counting envelope must work for every finite horizon.
def H1 : Prop :=
  ∃ f : ℕ → ℕ, (∀ k, ∃ n, k ≤ f n) ∧
    (∀ ε > (0 : ℝ), (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop] fun n => (f n : ℝ)) ∧
    ∀ K : ℕ, ∃ B : Finset ℕ, IsSidon (B : Set ℕ) ∧
      ∀ n ≤ K, f n ≤ ((Set.Icc 1 n) ∩ (B : Set ℕ)).ncard

-- Compactness for finite Sidon prefixes with any unbounded envelope.
def H2 : Prop :=
  ∀ f : ℕ → ℕ, (∀ k, ∃ n, k ≤ f n) →
    (∀ K : ℕ, ∃ B : Finset ℕ, IsSidon (B : Set ℕ) ∧
      ∀ n ≤ K, f n ≤ ((Set.Icc 1 n) ∩ (B : Set ℕ)).ncard) →
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧ ∀ n, f n ≤ ((Set.Icc 1 n) ∩ A).ncard
end OMA.R_Erdos39_erdos_39_R1
end
-- STEP Erdos39.erdos_39.R1.H2
example : OMA.R_Erdos39_erdos_39_R1.H2 := by
  unfold OMA.R_Erdos39_erdos_39_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos39.erdos_39.R1.H2
-- END Erdos39.erdos_39.R1

-- BEGIN Erdos390.erdos_390.R1
section

-- Reduction Erdos390.erdos_390.R1 of Erdős Problem 390
-- Credit: @sntntHb
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Sketch. Write u(n) = f(n) - 2n and g(n) = n / log n. The problem asks for a constant c with
-- u ~ c * g. We separate the order of magnitude from the existence of the constant:
-- * H1 (known): the lower half of the Erdős–Guy–Selfridge bound u(n) ≫ n / log n [EGS82]. It is
--   the lower half of `Erdos390.erdos_390.variants.theta`, already formalized in this repository.
-- * H2 (open): the ratio u(n) / g(n) converges to some real limit L.
-- Then L ≥ c > 0 by H1, and u / (L * g) = (u / g) / L → 1, so u ~ L * g.

namespace OMA.R_Erdos390_erdos_390_R1

open Filter Asymptotics Topology

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * ((n : ℝ) / Real.log n) ≤ (Erdos390.f n : ℝ) - 2 * n

def H2 : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ => ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n))
    atTop (𝓝 L)

lemma g_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) / Real.log n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log n := Real.log_pos hn'
  exact div_pos (by linarith) hlog
end OMA.R_Erdos390_erdos_390_R1
end
-- STEP Erdos390.erdos_390.R1.H1
example : OMA.R_Erdos390_erdos_390_R1.H1 := by
  unfold OMA.R_Erdos390_erdos_390_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos390.erdos_390.R1.H1
-- END Erdos390.erdos_390.R1

-- BEGIN Erdos393.erdos_393.R1
section

/-! Erdős and Graham ask whether f(n) tends to infinity. If f n = m, translating the factors of a
minimal factorisation of n! gives n! = (a + i_1) ... (a + i_t) with t at least 2 and every shift
in {0, ..., m}; this is H3. So it suffices that each of the finitely many equations
(a + i_1) ... (a + i_t) = n! with fixed distinct shifts has only finitely many solutions n. H1 is
the case of two factors, a (a + m) = n!, i.e. the Brocard type equation (2a + m)^2 = 4 n! + m^2;
Erdős and Graham note that even a (a + 1) = n! is open. H2 is the case of three or more factors.
Luca (2002) proved both under the abc conjecture; Berend and Osgood (1992) proved density zero. -/

namespace OMA.R_Erdos393_erdos_393_R1

open Finset Filter Erdos393
open scoped Nat Topology

private lemma two_factors
    (h1 : ∀ m : ℕ, 1 ≤ m → {n : ℕ | ∃ a : ℕ, a * (a + m) = n !}.Finite) (T : Finset ℕ)
    (hT : T.card = 2) : {n : ℕ | ∃ a : ℕ, ∏ i ∈ T, (a + i) = n !}.Finite := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · refine (h1 (y - x) (by omega)).subset ?_
    rintro n ⟨a, ha⟩
    refine ⟨a + x, ?_⟩
    rw [Finset.prod_pair hxy] at ha
    rw [← ha, show a + x + (y - x) = a + y by omega]
  · refine (h1 (x - y) (by omega)).subset ?_
    rintro n ⟨a, ha⟩
    refine ⟨a + y, ?_⟩
    rw [Finset.prod_pair hxy] at ha
    rw [← ha, show a + y + (x - y) = a + x by omega, mul_comm]

/-- Two factors: a (a + m) = n! has finitely many solutions n. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → {n : ℕ | ∃ a : ℕ, a * (a + m) = n !}.Finite

/-- Three or more factors: for fixed distinct shifts T, the product of a + i over i in T equals
n! for only finitely many n. -/
def H2 : Prop := ∀ T : Finset ℕ, 3 ≤ T.card →
  {n : ℕ | ∃ a : ℕ, ∏ i ∈ T, (a + i) = n !}.Finite

/-- A minimal factorisation of n!, translated, is a product of shifts of a by at least two
distinct elements of {0, ..., f n}. -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n →
  ∃ T ⊆ Finset.range (f n + 1), 2 ≤ T.card ∧ ∃ a : ℕ, ∏ i ∈ T, (a + i) = n !
end OMA.R_Erdos393_erdos_393_R1
end
-- STEP Erdos393.erdos_393.R1.H3
example : OMA.R_Erdos393_erdos_393_R1.H3 := by
  unfold OMA.R_Erdos393_erdos_393_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos393.erdos_393.R1.H3
-- END Erdos393.erdos_393.R1

-- BEGIN Erdos393.erdos_393.variants.berend_osgood.R1
section

/-!
# Berend–Osgood density zero for the polynomial-factorial family

Reduction for `erdos_393.variants.berend_osgood`.

The target: for every `m`, the set `{n | f n = m}` has density zero.

- `H1` is the Berend–Osgood density-zero theorem for the family of polynomials
  `prod_{j in S} (X + j)` (degree ≥ 2): for each `m ≥ 1` and each `S ⊆ [0, m]`
  containing `0` and `m`, the set of `n` with `exists a, prod_{j in S}(a + j) = n!`
  has density zero. This is the deep step (G-functions, Chudnovsky) and is not
  in Mathlib.
- `H2` is the factorial-set characterization: for `m ≥ 1`, `f n = m` gives
  `exists S, exists a, S ⊆ [0, m], 0 ∈ S, m ∈ S, prod_{j in S}(a + j) = n!`.

`main` proves the target from `H1 → H2`: the `m = 0` case is finite (junk values),
and the `m ≥ 1` case is a finite union of density-zero sets (each Sol(S) is
density zero by `H1` and finite unions preserve density zero).
-/

namespace OMA.R_Erdos393_erdos_393_variants_berend_osgood_R1

open scoped Nat
open Filter

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ S : Finset ℕ, S ⊆ Finset.Icc 0 m → 0 ∈ S → m ∈ S →
    {n : ℕ | ∃ a : ℕ, ∏ j ∈ S, (a + j) = n !}.HasDensity 0

def H2 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → Erdos393.f n = m →
    ∃ a : ℕ, ∃ S : Finset ℕ, S ⊆ Finset.Icc 0 m ∧ 0 ∈ S ∧ m ∈ S ∧ ∏ j ∈ S, (a + j) = n !

/-- Finite unions of density-zero sets are density zero. -/
lemma union_hasDensity_zero (valid : Finset (Finset ℕ)) (F : Finset ℕ → Set ℕ)
    (hF : ∀ S ∈ valid, (F S).HasDensity 0) :
    (⋃ S ∈ valid, F S).HasDensity 0 := by
  have hbound : ∀ b : ℕ,
      ((⋃ S ∈ valid, F S) ∩ Set.Iio b).ncard ≤ ∑ S ∈ valid, (F S ∩ Set.Iio b).ncard := by
    intro b
    have hst : ((⋃ S ∈ valid, F S) ∩ Set.Iio b) = ⋃ S ∈ valid, (F S ∩ Set.Iio b) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxS, hxb⟩ := hx
        obtain ⟨S, hxS'⟩ := Set.mem_iUnion.mp hxS
        obtain ⟨hSmem, hxSol⟩ := Set.mem_iUnion.mp hxS'
        exact Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨hSmem, ⟨hxSol, hxb⟩⟩⟩
      · intro hx
        obtain ⟨S, hxS'⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hSmem, h⟩ := Set.mem_iUnion.mp hxS'
        obtain ⟨hxSol, hxb⟩ := h
        exact ⟨Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨hSmem, hxSol⟩⟩, hxb⟩
    rw [hst]
    exact Finset.set_ncard_biUnion_le valid _
  have hsum_aux : ∀ J : Finset (Finset ℕ), (∀ S ∈ J, (F S).HasDensity 0) →
      Tendsto (fun b : ℕ => ∑ S ∈ J, ((F S ∩ Set.Iio b).ncard / (Set.Iio b).ncard : ℝ)) atTop (nhds 0) := by
    intro J
    induction J using Finset.induction with
    | empty => intro _; simp
    | insert x s hx ih =>
      intro hJ
      simp only [Finset.sum_insert hx]
      have hx_dens : (F x).HasDensity 0 := hJ x (Finset.mem_insert.mpr (Or.inl rfl))
      simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter] at hx_dens
      have h := hx_dens.add (ih (fun S hS => hJ S (Finset.mem_insert.mpr (Or.inr hS))))
      simpa using h
  have hsum : Tendsto (fun b : ℕ => ∑ S ∈ valid, ((F S ∩ Set.Iio b).ncard / (Set.Iio b).ncard : ℝ)) atTop (nhds 0) :=
    hsum_aux valid hF
  set U : Set ℕ := ⋃ S ∈ valid, F S with hU
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum ?_ ?_
  · exact fun b => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro b
    by_cases hb : b = 0
    · simp [hb]
    · have hpos : 0 < (Set.Iio b).ncard := by
        rw [Set.ncard_Iio_nat]
        exact Nat.pos_of_ne_zero hb
      have hnum : ((U ∩ Set.Iio b).ncard) ≤ ∑ S ∈ valid, (F S ∩ Set.Iio b).ncard := hbound b
      have hnumℝ : ((U ∩ Set.Iio b).ncard : ℝ) ≤ ∑ S ∈ valid, ((F S ∩ Set.Iio b).ncard : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast hnum
      calc ((U ∩ Set.Iio b).ncard / (Set.Iio b).ncard : ℝ)
          ≤ (∑ S ∈ valid, ((F S ∩ Set.Iio b).ncard : ℝ)) / (Set.Iio b).ncard :=
            div_le_div₀ (by positivity) hnumℝ (Nat.cast_pos.mpr hpos) le_rfl
        _ = ∑ S ∈ valid, ((F S ∩ Set.Iio b).ncard / (Set.Iio b).ncard : ℝ) := by
            rw [Finset.sum_div]

/-- A subset of a density-zero set is density zero. -/
lemma hasDensity_zero_of_subset {s t : Set ℕ} (hs : s ⊆ t) (ht : t.HasDensity 0) :
    s.HasDensity 0 := by
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter]
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter] at ht
  have hbound : ∀ b : ℕ, ((s ∩ Set.Iio b).ncard / (Set.Iio b).ncard : ℝ) ≤ ((t ∩ Set.Iio b).ncard / (Set.Iio b).ncard : ℝ) := by
    intro b
    by_cases hb : b = 0
    · simp [hb]
    · have hst : s ∩ Set.Iio b ⊆ t ∩ Set.Iio b := fun x hx => ⟨hs hx.1, hx.2⟩
      have hpos : 0 < (Set.Iio b).ncard := by
        rw [Set.ncard_Iio_nat]
        exact Nat.pos_of_ne_zero hb
      have hnum : (s ∩ Set.Iio b).ncard ≤ (t ∩ Set.Iio b).ncard :=
        Set.ncard_le_ncard hst
      exact div_le_div₀ (by positivity) (by exact_mod_cast hnum) (Nat.cast_pos.mpr hpos) le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbound
end OMA.R_Erdos393_erdos_393_variants_berend_osgood_R1
end
-- STEP Erdos393.erdos_393.variants.berend_osgood.R1.H1
example : OMA.R_Erdos393_erdos_393_variants_berend_osgood_R1.H1 := by
  unfold OMA.R_Erdos393_erdos_393_variants_berend_osgood_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos393.erdos_393.variants.berend_osgood.R1.H1
-- STEP Erdos393.erdos_393.variants.berend_osgood.R1.H2
example : OMA.R_Erdos393_erdos_393_variants_berend_osgood_R1.H2 := by
  unfold OMA.R_Erdos393_erdos_393_variants_berend_osgood_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos393.erdos_393.variants.berend_osgood.R1.H2
-- END Erdos393.erdos_393.variants.berend_osgood.R1

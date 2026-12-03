import Mathlib
import FormalConjectures.GreensOpenProblems.«92»
import FormalConjectures.GreensOpenProblems.«93»
import FormalConjectures.GreensOpenProblems.«95»
import FormalConjectures.GreensOpenProblems.«97»
import FormalConjectures.Wikipedia.Grimm
import FormalConjectures.Wikipedia.GromovPolynomialGrowth
import FormalConjectures.Wikipedia.GyarfasSumnerConjecture
import FormalConjectures.Wikipedia.Hadamard
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option maxHeartbeats 40000

-- BEGIN Green92.green_92.variants.chase_upper.R2
section

-- Credit: @garrytaulu
namespace OMA.R_Green92_green_92_variants_chase_upper_R2

open Finset Filter Green92
open scoped Classical

/-- Bound the summed overlap of single-trace laws at Chase's sample count.
A trace outside the support of x has zero contribution to the affinity. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let m := ⌈Real.exp (C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log n ^ 5)⌉₊
    let masks := (univ : Finset (Finset (Fin n)))
    let law (x : Fin n → Bool) (w : List Bool) : ℝ :=
      ((masks.filter fun S => Green92.trace x S = w).card : ℝ) / masks.card
    let affinity (x y : Fin n → Bool) : ℝ :=
      ∑ w ∈ masks.image (Green92.trace x),
        Real.sqrt (law x w) * Real.sqrt (law y w)
    ∀ x, (∑ y ∈ univ.erase x, (affinity x y) ^ m) ≤ (1 / 10 : ℝ)

/-- For every sample count, maximum likelihood bounds the error at each true
string by the sum of its pairwise affinities raised to the sample count.
An incorrect output y has likelihood at least that of the true x. On this
event, its probability under x is bounded by the geometric mean of the two
likelihoods. Independence factors the sum over trace tuples. -/
def H2 : Prop :=
  ∀ n m : ℕ,
    let masks := (univ : Finset (Finset (Fin n)))
    let law (x : Fin n → Bool) (w : List Bool) : ℝ :=
      ((masks.filter fun S => Green92.trace x S = w).card : ℝ) / masks.card
    let affinity (x y : Fin n → Bool) : ℝ :=
      ∑ w ∈ masks.image (Green92.trace x),
        Real.sqrt (law x w) * Real.sqrt (law y w)
    ∃ R : (Fin m → List Bool) → Fin n → Bool, ∀ x,
      1 - (∑ y ∈ univ.erase x, (affinity x y) ^ m) ≤ successProb R x
end OMA.R_Green92_green_92_variants_chase_upper_R2
end
-- STEP Green92.green_92.variants.chase_upper.R2.H2
example : OMA.R_Green92_green_92_variants_chase_upper_R2.H2 := by
  unfold OMA.R_Green92_green_92_variants_chase_upper_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green92.green_92.variants.chase_upper.R2.H2
-- END Green92.green_92.variants.chase_upper.R2

-- BEGIN Green93.green_93.variants.bskk_large.R1
section

/-!
The small- and intermediate-degree bounds from Bary-Soroker, Koukoulopoulos and Kozma,
*Irreducibility of random polynomials: general measures*, Sections 2.1, 2.2 and 3.1.
The two hypotheses absorb fixed constants into the exponent and degree threshold.
The reduction proves that their finite counts bound the reducible sample.
-/

namespace OMA.R_Green93_green_93_variants_bskk_large_R1

open Polynomial

/-- The conditional count of vectors admitting a positive divisor of degree at most `n^(1/10)`. -/
def H1 : Prop := by
  classical
  exact ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ M n : ℕ, 34 ≤ M → n₀ ≤ n →
    (Real.log (M : ℝ)) ^ 3 ≤ n →
    let eligible := (Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
      (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0
    ((eligible.filter fun a => ∃ g : ℤ[X], g ∣ Green93.monicPoly (fun j => (a j : ℕ)) ∧
      0 < g.natDegree ∧ (g.natDegree : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ)).card : ℝ) ≤
      ((n : ℝ) ^ (-c) / 2) * eligible.card

/-- The conditional count in the remaining degree range, up to half the degree. -/
def H2 : Prop := by
  classical
  exact ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ M n : ℕ, 34 ≤ M → n₀ ≤ n →
    (Real.log (M : ℝ)) ^ 3 ≤ n →
    let eligible := (Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
      (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0
    ((eligible.filter fun a => ∃ g : ℤ[X], g ∣ Green93.monicPoly (fun j => (a j : ℕ)) ∧
      (n : ℝ) ^ (1 / 10 : ℝ) ≤ (g.natDegree : ℝ) ∧ 2 * g.natDegree ≤ n).card : ℝ) ≤
      ((n : ℝ) ^ (-c) / 2) * eligible.card

lemma green93_monic_of_degree {n : ℕ} (a : Fin n → ℕ) :
    IsMonicOfDegree (Green93.monicPoly a) n := by
  cases n with
  | zero => simp [Green93.monicPoly]
  | succ n =>
    unfold Green93.monicPoly
    apply (isMonicOfDegree_X_pow ℤ (n + 1)).add_right
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) (Nat.lt_succ_self n)
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

lemma green93_coeff_below {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    (Green93.monicPoly a).coeff i.val = (a i : ℤ) := by
  classical
  simp only [Green93.monicPoly, coeff_add, coeff_X_pow, if_neg i.isLt.ne, zero_add,
    finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact if_neg (fun h => hji (Fin.ext h.symm))
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

open scoped Classical in
lemma green93_sample_nonempty {M n : ℕ} (hM : 1 ≤ M) (hn : 0 < n) :
    (Finset.univ.filter fun a : Fin n → Fin (M + 1) =>
      (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0).Nonempty := by
  let ones : Fin n → Fin (M + 1) := fun _ => ⟨1, by omega⟩
  refine ⟨ones, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have h := green93_coeff_below (fun j => (ones j : ℕ)) ⟨0, hn⟩
  rw [h]
  norm_num [ones]

lemma green93_small_factor_of_reducible (f : ℤ[X]) (hm : f.Monic)
    (hpos : 0 < f.natDegree) (hirr : ¬ Irreducible f) :
    ∃ g : ℤ[X], g ∣ f ∧ 0 < g.natDegree ∧ 2 * g.natDegree ≤ f.natDegree := by
  classical
  have hf : f ≠ 1 := by
    intro heq
    simp [heq] at hpos
  rw [hm.irreducible_iff_lt_natDegree_lt hf] at hirr
  push Not at hirr
  obtain ⟨g, -, hg, hdvd⟩ := hirr
  rw [Finset.mem_Ioc] at hg
  exact ⟨g, hdvd, hg.1, by omega⟩
end OMA.R_Green93_green_93_variants_bskk_large_R1
end
-- STEP Green93.green_93.variants.bskk_large.R1.H1
example : OMA.R_Green93_green_93_variants_bskk_large_R1.H1 := by
  unfold OMA.R_Green93_green_93_variants_bskk_large_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green93.green_93.variants.bskk_large.R1.H1
-- END Green93.green_93.variants.bskk_large.R1

-- BEGIN Green93.green_93.variants.bskk_large.R2
section

/-!
Specialize the four-prime criterion of Bary-Soroker, Koukoulopoulos and Kozma,
*Irreducibility of random polynomials: general measures*, Theorem 7 and §3.1.
The integer certificate for H1 is available under commit 15843676a74a9e6d1ad0febd612fa4ffdd310396
in witeg4/open-math-agents. It actually gives 993/1000. Its short-range
verification needs only 35 through 69; splitting a box into consecutive
blocks extends the estimate to all larger lengths.
The finite-sample polynomial lemmas below are from the R1 reduction by @justusklocke-cloud.
-/

namespace OMA.R_Green93_green_93_variants_bskk_large_R2

open Polynomial Filter
open scoped Topology

/-- A uniform strict gap for the four-prime Fourier criterion. -/
def H1 : Prop := ∀ N Q R l : ℕ, 35 ≤ N → Q*R=210 → 1<Q → l<R →
  (∑ k ∈ Finset.range Q, ‖(∑ j ∈ Finset.range N,
    (Complex.exp (Complex.I * ((Real.pi/105 : ℝ):ℂ)) ^ (k*R+l*Q)) ^ j)/(N:ℂ)‖) / Real.sqrt Q ≤ 199/200

/-- The four-prime factor-exclusion estimate, conditional on a nonzero constant term.
Theorem 7 allows a fixed constant in front of the power saving; decreasing its
positive exponent and enlarging the degree threshold absorbs that constant. -/
def H2 : Prop := by
  classical
  exact ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ M n : ℕ, 1 ≤ M → n₀ ≤ n →
    (Real.log (M : ℝ)) ^ 3 ≤ n →
    (∀ Q R l : ℕ, Q*R=210 → 1<Q → l<R →
      (∑ k ∈ Finset.range Q, ‖(∑ j ∈ Finset.range (M+1),
    (Complex.exp (Complex.I * ((Real.pi/105 : ℝ):ℂ)) ^ (k*R+l*Q)) ^ j)/((M+1:ℕ):ℂ)‖) / Real.sqrt Q ≤ 1 - (n:ℝ)^(-(1/10:ℝ))) →
    let eligible := (Finset.univ : Finset (Fin n → Fin (M+1))).filter fun a =>
      (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0
    ((eligible.filter fun a => ∃ g : ℤ[X], g ∣ Green93.monicPoly (fun j => (a j : ℕ)) ∧
      0 < g.natDegree ∧ 2*g.natDegree ≤ n).card : ℝ) ≤
      (n:ℝ)^(-c) * eligible.card

lemma green93_monic_of_degree {n : ℕ} (a : Fin n → ℕ) :
    IsMonicOfDegree (Green93.monicPoly a) n := by
  cases n with
  | zero => simp [Green93.monicPoly]
  | succ n =>
    unfold Green93.monicPoly
    apply (isMonicOfDegree_X_pow ℤ (n + 1)).add_right
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) (Nat.lt_succ_self n)
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

lemma green93_coeff_below {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    (Green93.monicPoly a).coeff i.val = (a i : ℤ) := by
  classical
  simp only [Green93.monicPoly, coeff_add, coeff_X_pow, if_neg i.isLt.ne, zero_add,
    finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact if_neg (fun h => hji (Fin.ext h.symm))
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

open scoped Classical in
lemma green93_sample_nonempty {M n : ℕ} (hM : 1 ≤ M) (hn : 0 < n) :
    (Finset.univ.filter fun a : Fin n → Fin (M + 1) =>
      (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0).Nonempty := by
  let ones : Fin n → Fin (M + 1) := fun _ => ⟨1, by omega⟩
  refine ⟨ones, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have h := green93_coeff_below (fun j => (ones j : ℕ)) ⟨0, hn⟩
  rw [h]
  norm_num [ones]

lemma green93_small_factor_of_reducible (f : ℤ[X]) (hm : f.Monic)
    (hpos : 0 < f.natDegree) (hirr : ¬ Irreducible f) :
    ∃ g : ℤ[X], g ∣ f ∧ 0 < g.natDegree ∧ 2 * g.natDegree ≤ f.natDegree := by
  classical
  have hf : f ≠ 1 := by
    intro heq
    simp [heq] at hpos
  rw [hm.irreducible_iff_lt_natDegree_lt hf] at hirr
  push Not at hirr
  obtain ⟨g, -, hg, hdvd⟩ := hirr
  rw [Finset.mem_Ioc] at hg
  exact ⟨g, hdvd, hg.1, by omega⟩
end OMA.R_Green93_green_93_variants_bskk_large_R2
end
-- STEP Green93.green_93.variants.bskk_large.R2.H1
example : OMA.R_Green93_green_93_variants_bskk_large_R2.H1 := by
  unfold OMA.R_Green93_green_93_variants_bskk_large_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green93.green_93.variants.bskk_large.R2.H1
-- END Green93.green_93.variants.bskk_large.R2

-- BEGIN Green95.green_95.variants.three_palindromes.R1
section

-- Reduction Green95.green_95.variants.three_palindromes.R1 of Cilleruelo, Luca and Baxter. — three palindromes
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Every positive integer is a sum of three base-`g` palindromes, split at the single-digit range

The theorem of Cilleruelo, Luca and Baxter is proved by strong induction on the number of base-`g`
digits of `n`, feeding a base case into a digit-by-digit construction.  The two ingredients are
genuinely separate:

* `H1` is the base case of that induction: a positive `n` below the base `g` has a single digit, so
  it is already a palindrome, and `n = n + 0 + 0` writes it as a sum of three palindromes (`0` is a
  palindrome in every base, since `Nat.digits g 0 = []`).  Nothing about the digits of `n` beyond
  `Nat.digits g n = [n]` is needed.
* `H2` is the induction step: every `n` with at least two base-`g` digits, i.e. `g ≤ n`, is a sum of
  three palindromes.  This is where the whole of the mathematical difficulty lies.

Splitting at `g` isolates the (base-free) single-digit case, which is uniform in `g`, from the
digit-manipulation argument for larger `n`.
-/

namespace OMA.R_Green95_green_95_variants_three_palindromes_R1

open Green95

/-- The single-digit case: every `n` with `0 < n < g` is a sum of three base-`g` palindromes. -/
def H1 : Prop :=
  ∀ g : ℕ, 5 ≤ g → ∀ n : ℕ, 0 < n → n < g →
    ∃ p q r, IsPalindrome g p ∧ IsPalindrome g q ∧ IsPalindrome g r ∧ p + q + r = n

/-- The induction step: every `n ≥ g` is a sum of three base-`g` palindromes. -/
def H2 : Prop :=
  ∀ g : ℕ, 5 ≤ g → ∀ n : ℕ, g ≤ n →
    ∃ p q r, IsPalindrome g p ∧ IsPalindrome g q ∧ IsPalindrome g r ∧ p + q + r = n
end OMA.R_Green95_green_95_variants_three_palindromes_R1
end
-- STEP Green95.green_95.variants.three_palindromes.R1.H1
example : OMA.R_Green95_green_95_variants_three_palindromes_R1.H1 := by
  unfold OMA.R_Green95_green_95_variants_three_palindromes_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green95.green_95.variants.three_palindromes.R1.H1
-- STEP Green95.green_95.variants.three_palindromes.R1.H2
example : OMA.R_Green95_green_95_variants_three_palindromes_R1.H2 := by
  unfold OMA.R_Green95_green_95_variants_three_palindromes_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green95.green_95.variants.three_palindromes.R1.H2
-- END Green95.green_95.variants.three_palindromes.R1

-- BEGIN Green97.green_97.variants.bowtell_keevash.R1
section

/-! Reduction of the Bowtell-Keevash theorem (`Green97.green_97.variants.bowtell_keevash`) on
the toroidal n-queens count `T(n)` for `n = 1, 5 (mod 6)` to logarithmic upper (H1) and lower
(H2) bounds: `log (T(n)) / n - log n -> -3`. In `main`, we convert the two-sided logarithmic
asymptotic via `Real.continuous_exp` and the identity `exp (log T(n) / n - log n) =
T(n)^(1/n) / n` (valid once `T(n) > 0` and `n > 0`). -/

namespace OMA.R_Green97_green_97_variants_bowtell_keevash_R1

open Filter Topology Green97

/-- Logarithmic upper bound [BoKe21]: along `toroidalDegrees`, eventually
`log (numToroidalQueens n) / n - log n <= -3 + ε`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in toroidalDegrees,
    Real.log (numToroidalQueens n : ℝ) / (n : ℝ) - Real.log (n : ℝ) ≤ -3 + ε

/-- Logarithmic lower bound [BoKe21]: along `toroidalDegrees`, eventually `0 < numToroidalQueens n`
and `-3 - ε <= log (numToroidalQueens n) / n - log n`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in toroidalDegrees,
    0 < numToroidalQueens n ∧
      -3 - ε ≤ Real.log (numToroidalQueens n : ℝ) / (n : ℝ) - Real.log (n : ℝ)
end OMA.R_Green97_green_97_variants_bowtell_keevash_R1
end
-- STEP Green97.green_97.variants.bowtell_keevash.R1.H1
example : OMA.R_Green97_green_97_variants_bowtell_keevash_R1.H1 := by
  unfold OMA.R_Green97_green_97_variants_bowtell_keevash_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green97.green_97.variants.bowtell_keevash.R1.H1
-- END Green97.green_97.variants.bowtell_keevash.R1

-- BEGIN Green97.green_97.variants.eberhard_manners_mrazovic.R1
section

-- Credit: @marcusbuffett. The complete-mapping normalization was also noted by @MechaNuggan.
namespace OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R1
open Green97 Filter Asymptotics
open scoped Nat

/-- The cyclic-group transversal estimate in the complete-mapping normalization. -/
def H1 : Prop :=
  (fun n : ℕ ↦ (Nat.card {σ : Equiv.Perm (ZMod n) //
    Function.Bijective fun x ↦ x + σ x} : ℝ)) ~[atTop ⊓ principal {n : ℕ | Odd n}]
      fun n ↦ Real.exp (-(1 / 2)) * (n.factorial : ℝ)^2 / (n : ℝ)^(n-1)

/-- For each complete mapping there is a free choice of the first bijection labeling its rows. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → numAdditiveTriples n = n.factorial *
    Nat.card {σ : Equiv.Perm (ZMod n) // Function.Bijective fun x ↦ x + σ x}
end OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R1
end
-- STEP Green97.green_97.variants.eberhard_manners_mrazovic.R1.H2
example : OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R1.H2 := by
  unfold OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green97.green_97.variants.eberhard_manners_mrazovic.R1.H2
-- END Green97.green_97.variants.eberhard_manners_mrazovic.R1

-- BEGIN Green97.green_97.variants.simkin.R2
section

/-!
Reduction of Simkin's theorem following Simkin, Adv. Math. 427 (2023),
Theorems 1.1 and 2.24, Claim 3.4, Lemma 3.5, and Section 6.
S consists of the entropy scores of finite square step densities.
A is the density on each cell, rather than its mass. The two orientations
give complementary diagonal densities d at successive knots, interpolated
affinely between knots. The cancellation of the uniform reference terms
leaves the constant -3 in this normalization.

H1 is the variational counting principle without a numerical approximation.
H2 is a uniform upper certificate for all finite step densities, without
a board-counting assertion. H3 is a single finite lower witness, for which
the 12 by 12 matrix in Claim 6.2 suffices. R1 instead asks for direct bounds
on the numbers of placements. A numerical estimate with uncontrolled error
is insufficient for either strict inequality.
-/

namespace OMA.R_Green97_green_97_variants_simkin_R2
open Filter Topology

/-- The enumeration rate equals the supremum of the finite-grid entropy scores. -/
def H1 : Prop :=
  let S : Set ℝ := {r | ∃ N : ℕ, 0 < N ∧ ∃ A : Fin N → Fin N → ℝ,
    let f := fun x : ℝ ↦ x * Real.log x
    let d := fun (b : Bool) (k : ℕ) ↦ 1 - (∑ i : Fin N, ∑ j : Fin N,
      if i.val + j.val + 1 = k then A i (if b then j.rev else j) else 0) / N
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = N) ∧ (∀ j, ∑ i, A i j = N) ∧
    (∀ b (k : Fin (2*N+1)), 0 ≤ d b k.val) ∧ r = -3 - (∑ i, ∑ j, f (A i j)) / (N : ℝ)^2 -
      (∑ b : Bool, ∑ k : Fin (2*N), ∫ t in (0:ℝ)..1,
        f ((1-t) * d b k.val + t * d b (k.val+1))) / N}
  ∃ s : ℝ, IsLUB S s ∧
    Tendsto (fun n : ℕ ↦ (Green97.numQueens n : ℝ) ^ ((1 : ℝ) / n) / n)
      atTop (𝓝 (Real.exp s))

/-- Uniform upper certificate with a strict margin. -/
def H2 : Prop :=
  let S : Set ℝ := {r | ∃ N : ℕ, 0 < N ∧ ∃ A : Fin N → Fin N → ℝ,
    let f := fun x : ℝ ↦ x * Real.log x
    let d := fun (b : Bool) (k : ℕ) ↦ 1 - (∑ i : Fin N, ∑ j : Fin N,
      if i.val + j.val + 1 = k then A i (if b then j.rev else j) else 0) / N
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = N) ∧ (∀ j, ∑ i, A i j = N) ∧
    (∀ b (k : Fin (2*N+1)), 0 ≤ d b k.val) ∧ r = -3 - (∑ i, ∑ j, f (A i j)) / (N : ℝ)^2 -
      (∑ b : Bool, ∑ k : Fin (2*N), ∫ t in (0:ℝ)..1,
        f ((1-t) * d b k.val + t * d b (k.val+1))) / N}
  ∃ u : ℝ, u < -1.94 ∧ ∀ t ∈ S, t ≤ u

/-- A finite step density giving a strict lower certificate. -/
def H3 : Prop :=
  let S : Set ℝ := {r | ∃ N : ℕ, 0 < N ∧ ∃ A : Fin N → Fin N → ℝ,
    let f := fun x : ℝ ↦ x * Real.log x
    let d := fun (b : Bool) (k : ℕ) ↦ 1 - (∑ i : Fin N, ∑ j : Fin N,
      if i.val + j.val + 1 = k then A i (if b then j.rev else j) else 0) / N
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = N) ∧ (∀ j, ∑ i, A i j = N) ∧
    (∀ b (k : Fin (2*N+1)), 0 ≤ d b k.val) ∧ r = -3 - (∑ i, ∑ j, f (A i j)) / (N : ℝ)^2 -
      (∑ b : Bool, ∑ k : Fin (2*N), ∫ t in (0:ℝ)..1,
        f ((1-t) * d b k.val + t * d b (k.val+1))) / N}
  ∃ t ∈ S, -1.9449 < t
end OMA.R_Green97_green_97_variants_simkin_R2
end
-- STEP Green97.green_97.variants.simkin.R2.H2
example : OMA.R_Green97_green_97_variants_simkin_R2.H2 := by
  unfold OMA.R_Green97_green_97_variants_simkin_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green97.green_97.variants.simkin.R2.H2
-- STEP Green97.green_97.variants.simkin.R2.H3
example : OMA.R_Green97_green_97_variants_simkin_R2.H3 := by
  unfold OMA.R_Green97_green_97_variants_simkin_R2.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green97.green_97.variants.simkin.R2.H3
-- END Green97.green_97.variants.simkin.R2

-- BEGIN Grimm.grimm_conjecture.R1
section

-- Reduction Grimm.grimm_conjecture.R1 of Grimm's conjecture
-- Credit: @marcusbuffett

/-!
# Grimm's conjecture: runs of at most three composites, and the open rest

Grimm's conjecture says that to consecutive composite numbers `n, ..., n + k - 1` one can assign
distinct primes `p_i` with `p_i` dividing `n + i`.

* `H1`: the conjecture for `k ≤ 3`. Neighbours are coprime, and of two even numbers `n`, `n + 2`
  one is twice an odd number greater than one, which supplies an odd prime.
* `H2`: the conjecture for runs of length `k ≥ 4`. This is open (it is known for `k` small
  compared with `n`, by Ramachandra, Shorey and Tijdeman, and numerically far out).
-/

namespace OMA.R_Grimm_grimm_conjecture_R1

/-- Runs of at most three composites. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ 3 → (∀ i : Fin k, (n + i).Composite) →
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ (n + i)

/-- The open part: runs of four or more. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 4 ≤ k → (∀ i : Fin k, (n + i).Composite) →
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ (n + i)
end OMA.R_Grimm_grimm_conjecture_R1
end
-- STEP Grimm.grimm_conjecture.R1.H1
example : OMA.R_Grimm_grimm_conjecture_R1.H1 := by
  unfold OMA.R_Grimm_grimm_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Grimm.grimm_conjecture.R1.H1
-- END Grimm.grimm_conjecture.R1

-- BEGIN GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.R1
section

-- Reduction GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.R1 of Gromov's theorem on groups of polynomial growth
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Gromov's polynomial growth theorem: the two directions and a transfer lemma

The classical theorem is split along its standard proof; no new result is claimed.

* `H1` is Gromov's theorem proper (M. Gromov, *Groups of polynomial growth and expanding maps*,
  Publ. Math. IHES 53 (1981)): a finitely generated group of polynomial growth is virtually
  nilpotent.
* `H2` is the nilpotent case of the converse (J. A. Wolf, *Growth of finitely generated solvable
  groups and curvature of Riemannian manifolds*, J. Differential Geom. 2 (1968); the exact degree
  is the Bass–Guivarc'h formula): a finitely generated nilpotent group has polynomial growth.
* `H3` is the elementary transfer lemma: polynomial growth passes from a finite-index subgroup to
  the whole group (a finite-index subgroup is quasi-isometric to the group).

The hypotheses quantify over groups in `Type`. The assembly moves a finitely generated group
`G` of any universe to the isomorphic group `FreeGroup α ⧸ ker φ` in `Type`, where `φ` is a
surjection from a free group on a finite type, and transports polynomial growth and virtual
nilpotency along the isomorphism. Schreier's lemma (`Subgroup.fg_of_index_ne_zero` in Mathlib)
makes the finite-index nilpotent subgroup finitely generated.
-/

namespace OMA.R_GromovPolynomialGrowth_GromovPolynomialGrowthTheorem_R1

open GromovPolynomialGrowth

/-- Gromov (1981): a finitely generated group of polynomial growth is virtually nilpotent. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Group.FG G → HasPolynomialGrowth G → Group.IsVirtuallyNilpotent G

/-- Wolf (1968): a finitely generated nilpotent group has polynomial growth. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], Group.FG G → Group.IsNilpotent G → HasPolynomialGrowth G

/-- Polynomial growth of a finite-index subgroup implies polynomial growth of the group. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G), H.FiniteIndex → HasPolynomialGrowth H →
    HasPolynomialGrowth G

section transport

variable {G G' : Type*} [Group G] [Group G']

theorem mem_cayleyBall_map (e : G ≃* G') {S : Set G} {n : ℕ} {g : G}
    (hg : g ∈ CayleyBall S n) : e g ∈ CayleyBall (e '' S) n := by
  obtain ⟨l, hl, hS, rfl⟩ := hg
  refine ⟨l.map e, by simpa using hl, ?_, (map_list_prod e l).symm⟩
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  rcases hS t ht with h | h
  · exact Or.inl ⟨t, h, rfl⟩
  · exact Or.inr ⟨t⁻¹, h, map_inv e t⟩

theorem cayleyBall_map (e : G ≃* G') (S : Set G) (n : ℕ) :
    CayleyBall (e '' S) n = e '' CayleyBall S n := by
  ext x
  constructor
  · intro hx
    refine ⟨e.symm x, ?_, by simp⟩
    have h := mem_cayleyBall_map e.symm hx
    have hS : (e.symm : G' → G) '' ((e : G → G') '' S) = S := by
      rw [Set.image_image]
      simp
    rwa [hS] at h
  · rintro ⟨g, hg, rfl⟩
    exact mem_cayleyBall_map e hg

theorem growthFunction_map (e : G ≃* G') (S : Set G) (n : ℕ) :
    GrowthFunction (e '' S) n = GrowthFunction S n := by
  unfold GrowthFunction
  rw [cayleyBall_map e S n]
  exact Set.ncard_image_of_injective _ e.injective

theorem hasPolynomialGrowth_map (e : G ≃* G') (h : HasPolynomialGrowth G) :
    HasPolynomialGrowth G' := by
  obtain ⟨S, hSf, hSc, C, d, hC, hbound⟩ := h
  refine ⟨e '' S, hSf.image _, ?_, C, d, hC, fun n hn => ?_⟩
  · have := MonoidHom.map_closure (e : G →* G') S
    rw [hSc, Subgroup.map_top_of_surjective _ e.surjective] at this
    exact this.symm
  · rw [growthFunction_map e S n]
    exact hbound n hn

theorem isVirtuallyNilpotent_map (e : G ≃* G') (h : Group.IsVirtuallyNilpotent G) :
    Group.IsVirtuallyNilpotent G' := by
  obtain ⟨N, hN, hNf⟩ := h
  refine ⟨N.map (e : G →* G'), ?_, ⟨?_⟩⟩
  · exact Group.nilpotent_of_mulEquiv
      (N.equivMapOfInjective (e : G →* G') e.injective)
  · rw [Subgroup.index_map_equiv]
    exact hNf.index_ne_zero

end transport
end OMA.R_GromovPolynomialGrowth_GromovPolynomialGrowthTheorem_R1
end
-- STEP GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.R1.H1
example : OMA.R_GromovPolynomialGrowth_GromovPolynomialGrowthTheorem_R1.H1 := by
  unfold OMA.R_GromovPolynomialGrowth_GromovPolynomialGrowthTheorem_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.R1.H1
-- STEP GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.R1.H2
example : OMA.R_GromovPolynomialGrowth_GromovPolynomialGrowthTheorem_R1.H2 := by
  unfold OMA.R_GromovPolynomialGrowth_GromovPolynomialGrowthTheorem_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.R1.H2
-- STEP GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.R1.H3
example : OMA.R_GromovPolynomialGrowth_GromovPolynomialGrowthTheorem_R1.H3 := by
  unfold OMA.R_GromovPolynomialGrowth_GromovPolynomialGrowthTheorem_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.R1.H3
-- END GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.R1

-- BEGIN GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1
section

-- Reduction GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1 of The Gyárfás–Sumner conjecture (Gyárfás 1975, Sumner 1981).
-- Credit: @sntntHb
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Sketch: split the forbidden tree T by its shape.
--   H1: T has radius at most 2. Known (Kierstead-Penrice 1994); this is exactly the solved
--       companion variants.radius_two of the upstream file.
--   H2: every vertex of T has degree at most 2, i.e. T is a path. Known (Gyarfas 1987, the
--       companion variants.path, stated there for pathGraph n; here for trees of max degree 2,
--       which are isomorphic to paths).
--   H3: T has radius at least 3 and a vertex of degree at least 3: the open core of the
--       conjecture.
-- main: case split on the radius condition, then on the existence of a vertex of degree >= 3.

open GyarfasSumnerConjecture

namespace OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1

/-- Trees of radius at most two (Kierstead–Penrice). -/
def H1 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → (∃ c : W, ∀ w : W, T.dist c w ≤ 2) → ∃ f : ℕ → ℕ, IsChiBoundedBy T f

/-- Trees of maximum degree at most two, i.e. paths (Gyárfás). -/
def H2 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → (∀ w : W, T.degree w ≤ 2) → ∃ f : ℕ → ℕ, IsChiBoundedBy T f

/-- Trees of radius at least three with a vertex of degree at least three (open). -/
def H3 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : W, ∀ w : W, T.dist c w ≤ 2) → (∃ w : W, 3 ≤ T.degree w) →
      ∃ f : ℕ → ℕ, IsChiBoundedBy T f
end OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1
end
-- STEP GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H1
example : OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1.H1 := by
  unfold OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H1
-- STEP GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H2
example : OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1.H2 := by
  unfold OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H2
-- END GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1

-- BEGIN GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two.R1
section

/-! Reduction of the Kierstead-Penrice theorem (chi-boundedness of trees of radius at most 2)
to the star case (trees of radius 1, which follows from Ramsey's theorem) and the strict
radius-2 case, handling the radius-0 (singleton tree) case directly in `main`. -/

namespace OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_variants_radius_two_R1

open SimpleGraph

private lemma isChiBoundedBy_zero_of_dist_zero {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (c : W) (hc : ∀ w : W, T.dist c w = 0)
    (hconn : T.Connected) :
    GyarfasSumnerConjecture.IsChiBoundedBy T (fun _ => 0) := by
  intro V _ _ G _ hT
  have hV : IsEmpty V := by
    by_contra h
    rw [not_isEmpty_iff] at h
    obtain ⟨v⟩ := h
    have hsub : ∀ w : W, w = c := fun w =>
      ((hconn c w).dist_eq_zero_iff.mp (hc w)).symm
    refine hT ⟨⟨⟨fun _ => v, fun a b _ => by rw [hsub a, hsub b]⟩, ?_⟩⟩
    intro a b
    rw [hsub a, hsub b]
    simp
  simp

/-- Trees of radius 1 (stars) specify chi-bounded classes. -/
def H1 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → (∃ c : W, (∀ w : W, T.dist c w ≤ 1) ∧ (∃ w : W, T.dist c w = 1)) →
      ∃ f : ℕ → ℕ, GyarfasSumnerConjecture.IsChiBoundedBy T f

/-- Kierstead-Penrice (1994) for trees of radius exactly 2: every finite tree with a centre
at distance at most 2 from all vertices and distance 2 from some vertex specifies a
chi-bounded class. -/
def H2 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → (∃ c : W, (∀ w : W, T.dist c w ≤ 2) ∧ (∃ w : W, T.dist c w = 2)) →
      ∃ f : ℕ → ℕ, GyarfasSumnerConjecture.IsChiBoundedBy T f
end OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_variants_radius_two_R1
end
-- STEP GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two.R1.H1
example : OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_variants_radius_two_R1.H1 := by
  unfold OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_variants_radius_two_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two.R1.H1
-- STEP GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two.R1.H2
example : OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_variants_radius_two_R1.H2 := by
  unfold OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_variants_radius_two_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two.R1.H2
-- END GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two.R1

-- BEGIN Hadamard.HadamardConjecture.R1
section

-- Reduction Hadamard.HadamardConjecture.R1 of Hadamard's conjecture
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
# Hadamard's conjecture: Paley I, Paley II, and the odd residual core

Sylvester's doubling `M ↦ [[M, M], [M, -M]]` turns a Hadamard matrix of order `n`
into one of order `2n`, so it suffices to treat orders `4k` with `k` odd.
Paley's two constructions (R. E. A. C. Paley, *On orthogonal matrices*, 1933) give
Hadamard matrices of order `q + 1` for prime powers `q ≡ 3 (mod 4)` and of order
`2(q + 1)` for prime powers `q ≡ 1 (mod 4)`; for odd `k` they cover every `k` with
`4k - 1` or `2k - 1` a prime power.

* `H1` (Paley I, known): order `q + 1` for every prime power `q ≡ 3 (mod 4)`.
* `H2` (Paley II, known): order `2(q + 1)` for every prime power `q ≡ 1 (mod 4)`.
* `H3` (open core): order `4k` for every odd `k` such that neither `4k - 1` nor `2k - 1`
  is a prime power.

All three are stated with the orthogonality form `IsHadamard'` (`Mᵀ M = n`). `main`
proves Sylvester doubling, the 2-adic decomposition of `k`, the Paley case split, and
the passage from `Mᵀ M = n` to the determinant form `IsHadamard` used by the target.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R1

open Matrix Hadamard

/-- Paley I: a Hadamard matrix of order `q + 1` for each prime power `q ≡ 3 (mod 4)`. -/
def H1 : Prop :=
  ∀ q : ℕ, IsPrimePow q → q % 4 = 3 → ∃ M, IsHadamard' (n := q + 1) M

/-- Paley II: a Hadamard matrix of order `2(q + 1)` for each prime power `q ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ q : ℕ, IsPrimePow q → q % 4 = 1 → ∃ M, IsHadamard' (n := 2 * (q + 1)) M

/-- Open core: order `4k` for odd `k` not covered by either Paley construction. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    ∃ M, IsHadamard' (n := 4 * k) M

lemma had_cast {n m : ℕ} (h : n = m) :
    (∃ M, IsHadamard' (n := n) M) → ∃ M, IsHadamard' (n := m) M := by
  subst h
  exact id

lemma pm_neg {x : ℝ} (hx : x ∈ ({1, -1} : Finset ℝ)) : -x ∈ ({1, -1} : Finset ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with h | h <;> rw [h] <;> norm_num

/-- Sylvester doubling. -/
lemma had_double {n : ℕ} :
    (∃ M, IsHadamard' (n := n) M) → ∃ M, IsHadamard' (n := 2 * n) M := by
  rintro ⟨M, hpm, horth⟩
  let e : Fin (2 * n) ≃ Fin n ⊕ Fin n := (finCongr (two_mul n)).trans finSumFinEquiv.symm
  let A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks M M M (-M)
  refine ⟨A.submatrix e e, ?_, ?_⟩
  · intro i j
    simp only [submatrix_apply]
    rcases e i with a | a <;> rcases e j with b | b
    · exact hpm a b
    · exact hpm a b
    · exact hpm a b
    · simpa [A] using pm_neg (hpm a b)
  · have hAA : Aᵀ * A = diagonal (Sum.elim (fun _ => ((2 * n : ℕ) : ℝ)) fun _ => ((2 * n : ℕ) : ℝ)) := by
      simp only [A, fromBlocks_transpose, fromBlocks_multiply, transpose_neg, neg_mul, mul_neg,
        neg_neg, horth]
      rw [← fromBlocks_diagonal]
      congr 1
      · rw [← Nat.cast_add, ← two_mul]
        rfl
      · simp
      · simp
      · rw [← Nat.cast_add, ← two_mul]
        rfl
    rw [transpose_submatrix, submatrix_mul_equiv, hAA, submatrix_diagonal_equiv, ← diagonal_natCast]
    congr 1
    funext i
    simp only [Function.comp_apply]
    rcases e i with a | a <;> rfl

lemma had_pow_two (j k : ℕ) :
    (∃ M, IsHadamard' (n := 4 * k) M) → ∃ M, IsHadamard' (n := 4 * (2 ^ j * k)) M := by
  induction j with
  | zero => intro h; exact had_cast (by ring) h
  | succ j ih =>
    intro h
    exact had_cast (by ring) (had_double (ih h))

/-- `Mᵀ M = n` implies the determinant form (this direction is proved upstream in
`isHadamard_equiv_isHadamard'`; it is repeated here because that lemma also contains an
unproved converse direction). -/
lemma isHadamard_of_isHadamard' {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : Hadamard.IsHadamard' M) : Hadamard.IsHadamard M := by
  refine ⟨h.1, ?_⟩
  have h_det : (M.transpose * M).det = n ^ ((n : ℝ)) := by
    have : Matrix.diagonal (fun _ : Fin n => (n : ℝ)) = (n : Matrix (Fin n) (Fin n) ℝ) := rfl
    rw [h.2, ← this]
    norm_num
  simp only [Matrix.det_mul, Matrix.det_transpose] at h_det
  rw [← Real.sqrt_mul_self_eq_abs M.det, h_det]
  have : √(↑n ^ (n : ℝ)) = (↑n ^ (n : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt]
    · simp only [Real.rpow_natCast, Real.rpow_one]
    · simp only [Real.rpow_natCast, Nat.cast_nonneg, pow_nonneg]
  rw [this, ← Real.rpow_mul (Nat.cast_nonneg' n)]
  congr 1
  ring

lemma odd_case (h1 : H1) (h2 : H2) (h3 : H3) (k : ℕ) (hk : Odd k) :
    ∃ M, IsHadamard' (n := 4 * k) M := by
  obtain ⟨r, hr⟩ := hk
  by_cases hp : IsPrimePow (4 * k - 1)
  · exact had_cast (by omega) (h1 (4 * k - 1) hp (by omega))
  · by_cases hq : IsPrimePow (2 * k - 1)
    · exact had_cast (by omega) (h2 (2 * k - 1) hq (by omega))
    · exact h3 k ⟨r, hr⟩ hp hq
end OMA.R_Hadamard_HadamardConjecture_R1
end
-- STEP Hadamard.HadamardConjecture.R1.H1
example : OMA.R_Hadamard_HadamardConjecture_R1.H1 := by
  unfold OMA.R_Hadamard_HadamardConjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Hadamard.HadamardConjecture.R1.H1
-- STEP Hadamard.HadamardConjecture.R1.H2
example : OMA.R_Hadamard_HadamardConjecture_R1.H2 := by
  unfold OMA.R_Hadamard_HadamardConjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Hadamard.HadamardConjecture.R1.H2
-- END Hadamard.HadamardConjecture.R1

import Mathlib
import FormalConjectures.ErdosProblems.«131»
import FormalConjectures.ErdosProblems.«133»
import FormalConjectures.ErdosProblems.«137»
import FormalConjectures.ErdosProblems.«138»
import FormalConjectures.ErdosProblems.«13»
import FormalConjectures.ErdosProblems.«141»
import FormalConjectures.ErdosProblems.«142»
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Bertrand
set_option maxHeartbeats 40000

-- BEGIN Erdos13.erdos_13.variants.general.R3
section

/-!
# Erdős Problem 13 (general arity): split off the arities with at most one summand

For r = 0 the condition forbids every element (each a divides the empty sum 0), so A is empty.
For r = 1 the condition says that A is a divisibility antichain; grouping the elements of
[1, N] by their odd parts gives at most ⌈N/2⌉ elements. Both cases give the bound
N/(r+1) + 1. H1 records these elementary arities, H2 is the remaining problem for r ≥ 2,
where r = 2 is Bedert's theorem and r ≥ 3 is open.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos13_erdos_13_variants_general_R3

open Finset

/-- The bound for the arities 0 and 1. -/
def H1 : Prop :=
  ∀ r : ℕ, r ≤ 1 → ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin r → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
    (A.card : ℝ) ≤ (N : ℝ) / (r + 1) + C

/-- The bound for every arity r ≥ 2. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin r → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
    (A.card : ℝ) ≤ (N : ℝ) / (r + 1) + C
end OMA.R_Erdos13_erdos_13_variants_general_R3
end
-- STEP Erdos13.erdos_13.variants.general.R3.H1
example : OMA.R_Erdos13_erdos_13_variants_general_R3.H1 := by
  unfold OMA.R_Erdos13_erdos_13_variants_general_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos13.erdos_13.variants.general.R3.H1
-- END Erdos13.erdos_13.variants.general.R3

-- BEGIN Erdos131.erdos_131.variants.elrss.R1
section

/-!
The least element of a non-dividing set is the modulus. Partition the
other elements by their integer quotient, so each class has distinct
residues. Apply Olson to each class and apply Scherk–Kemperman to their
sets of subset sums. See Erdős, Lev, Rauzy, Sándor and Sárközy, 1999,
Theorem 3 and Corollary 1.
-/

-- Credit: @dk8827

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos131_erdos_131_variants_elrss_R1

/-- Olson's quadratic bound for a zero-sum-free set. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ R : Finset (ZMod n),
    (∀ T ⊆ R, T.Nonempty → ∑ x ∈ T, x ≠ 0) →
    R.card ^ 2 ≤ 9 * ((R.powerset.image fun T => ∑ x ∈ T, x).card - 1)

/-- The iterated Scherk–Kemperman bound applied to the cyclic group's capacity. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (J : Finset ℕ) (S : ℕ → Finset (ZMod n)),
    (∀ j ∈ J, (0 : ZMod n) ∈ S j) →
    (∀ f : ℕ → ZMod n, (∀ j ∈ J, f j ∈ S j) →
      (∑ j ∈ J, f j) = 0 → ∀ j ∈ J, f j = 0) →
    (∑ j ∈ J, ((S j).card - 1)) + 1 ≤ n
end OMA.R_Erdos131_erdos_131_variants_elrss_R1
end
-- STEP Erdos131.erdos_131.variants.elrss.R1.H1
example : OMA.R_Erdos131_erdos_131_variants_elrss_R1.H1 := by
  unfold OMA.R_Erdos131_erdos_131_variants_elrss_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos131.erdos_131.variants.elrss.R1.H1
-- STEP Erdos131.erdos_131.variants.elrss.R1.H2
example : OMA.R_Erdos131_erdos_131_variants_elrss_R1.H2 := by
  unfold OMA.R_Erdos131_erdos_131_variants_elrss_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos131.erdos_131.variants.elrss.R1.H2
-- END Erdos131.erdos_131.variants.elrss.R1

-- BEGIN Erdos133.erdos_133.variants.asymptotic.R1
section

/-! The conjecture f(n) ~ sqrt n for the minimal maximum degree of a triangle-free graph of
diameter 2 has two halves. The asymptotic lower bound (1 - eps) sqrt n <= f(n) is known; it is
the catalogue's solved variant Erdos133.erdos_133.variants.lower_bound. The matching asymptotic
upper bound is the open part: the best known constant is 2 / sqrt 3 (Füredi and Seress, see
Erdos133.erdos_133.variants.furedi_seress). -/

namespace OMA.R_Erdos133_erdos_133_variants_asymptotic_R1

open Filter Asymptotics

/-- The known asymptotic lower bound. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (1 - ε) * Real.sqrt (n : ℝ) ≤ (Erdos133.f n : ℝ)

/-- The open asymptotic upper bound. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (Erdos133.f n : ℝ) ≤ (1 + ε) * Real.sqrt (n : ℝ)
end OMA.R_Erdos133_erdos_133_variants_asymptotic_R1
end
-- STEP Erdos133.erdos_133.variants.asymptotic.R1.H1
example : OMA.R_Erdos133_erdos_133_variants_asymptotic_R1.H1 := by
  unfold OMA.R_Erdos133_erdos_133_variants_asymptotic_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos133.erdos_133.variants.asymptotic.R1.H1
-- STEP Erdos133.erdos_133.variants.asymptotic.R1.H2
example : OMA.R_Erdos133_erdos_133_variants_asymptotic_R1.H2 := by
  unfold OMA.R_Erdos133_erdos_133_variants_asymptotic_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos133.erdos_133.variants.asymptotic.R1.H2
-- END Erdos133.erdos_133.variants.asymptotic.R1

-- ANC R Erdos137.erdos_137.R1
section

-- Reduction Erdos137.erdos_137.R1 of Erdős Problem 137
-- Credit: @maxime-fleury
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos137_erdos_137_R1

/-- A powerful product of three consecutive positive integers. -/
def H1 : Prop := ∃ n : ℕ, (∏ x ∈ Finset.Ioc n (n + 3), x).Powerful

/-- A powerful product of four consecutive positive integers. -/
def H2 : Prop := ∃ n : ℕ, (∏ x ∈ Finset.Ioc n (n + 4), x).Powerful
end OMA.R_Erdos137_erdos_137_R1
end

-- BEGIN Erdos137.erdos_137.R1.H1.R1
section

/-! A width-three product is powerful exactly when there is a powerful triple
or a consecutive powerful pair whose remaining outer term is twice an odd
powerful number. This leaves a search over consecutive powerful pairs. -/

open Finset

namespace OMA.R_Erdos137_erdos_137_R1_H1_R1

def H1 : Prop :=
  ∃ a : ℕ, 0 < a ∧
    ((a.Powerful ∧ (a+1).Powerful ∧ (a+2).Powerful) ∨
    (4 ∣ a ∧ a.Powerful ∧ (a+1).Powerful ∧ ((a+2)/2).Powerful) ∨
    (4 ∣ a+2 ∧ (a/2).Powerful ∧ (a+1).Powerful ∧ (a+2).Powerful))

def H2 : Prop :=
  ∀ a : ℕ, 0 < a →
    ((a*(a+1)*(a+2)).Powerful ↔
    (a.Powerful ∧ (a+1).Powerful ∧ (a+2).Powerful) ∨
    (4 ∣ a ∧ a.Powerful ∧ (a+1).Powerful ∧ ((a+2)/2).Powerful) ∨
    (4 ∣ a+2 ∧ (a/2).Powerful ∧ (a+1).Powerful ∧ (a+2).Powerful))

section Proof

private theorem block_three (n : ℕ) :
    (∏ x ∈ Ioc n (n+3), x) = (n+1)*((n+1)+1)*((n+1)+2) := by
  have hRange : Ioc n (n+3) = insert (n+1) {n+2,n+3} := by
    ext x
    simp only [mem_Ioc,mem_insert,mem_singleton]
    omega
  have h₁ : n+1 ∉ ({n+2,n+3} : Finset ℕ) := by simp
  have h₂ : n+2 ∉ ({n+3} : Finset ℕ) := by simp
  rw [hRange,prod_insert h₁,prod_insert h₂,prod_singleton]
  ring
end Proof
end OMA.R_Erdos137_erdos_137_R1_H1_R1
end
-- STEP Erdos137.erdos_137.R1.H1.R1.H2
example : OMA.R_Erdos137_erdos_137_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos137_erdos_137_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos137.erdos_137.R1.H1.R1.H2
-- END Erdos137.erdos_137.R1.H1.R1

-- BEGIN Erdos137.erdos_137.R1.H2.R1
section

/-!
A length-four block can share only factors 2 and 3. Every prime above 3
must appear twice in its own term. The power of 2 is supplied automatically,
so one additional congruence handles the prime 3.
-/

open Finset

namespace OMA.R_Erdos137_erdos_137_R1_H2_R1

def H1 : Prop :=
  ∃ a : ℕ, 0 < a ∧
    (∀ x ∈ Ico a (a+4), ∀ p : ℕ, p.Prime → 3 < p → p ∣ x → p^2 ∣ x) ∧
    (a%3 = 0 ∨ 9 ∣ a+3-a%3)

def H2 : Prop :=
  ∀ a : ℕ, 0 < a →
    ((∏ x ∈ Ico a (a+4), x).Powerful ↔
      (∀ x ∈ Ico a (a+4), ∀ p : ℕ, p.Prime → 3 < p → p ∣ x → p^2 ∣ x) ∧
      (a%3 = 0 ∨ 9 ∣ a+3-a%3))

section Proof

private theorem block_four (n : ℕ) : Ioc n (n+4) = Ico (n+1) ((n+1)+4) := by
  ext x
  simp only [mem_Ioc,mem_Ico]
  omega
end Proof
end OMA.R_Erdos137_erdos_137_R1_H2_R1
end
-- STEP Erdos137.erdos_137.R1.H2.R1.H2
example : OMA.R_Erdos137_erdos_137_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos137_erdos_137_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos137.erdos_137.R1.H2.R1.H2
-- END Erdos137.erdos_137.R1.H2.R1

-- BEGIN Erdos137.erdos_137.variants.multiple_powerful_factors.R1
section

/-! Credit: @FelixDou.
Use the last b terms, where b is the smaller of the interval length and half
its upper endpoint, rounded down. A prime above b has at most one multiple
anywhere in the original interval. Disjoint short blocks therefore give
distinct primes of the required multiplicity. -/

namespace OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1

/-- Below the square threshold only a large prime divisor is needed.
Theorem 1 of P. Erdős, On consecutive integers (1955), guarantees such a divisor
in a block of length at most C b / log b starting above b. For each fixed a,
this length is eventually at most the requested floor of b/a. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → ∀ᶠ b in Filter.atTop, ∀ t : ℕ, b ≤ t → t + b / a ≤ b ^ 2 →
    ∃ x p : ℕ, t < x ∧ x ≤ t + b / a ∧ b < p ∧ p.Prime ∧ p ∣ x

/-- Above the square threshold, find a single term with a large prime factor
of multiplicity one in an interval of length a fixed fraction of b.
Under abc, Theorem 1' of A. Granville, On the scarcity of powerful binomial
coefficients (1999), gives this for the binomial coefficient with top t + b/a
and bottom b/a. The logarithm of the product of primes at most b is O(b),
whereas Granville's lower bound has logarithm at least a constant times
(b/a) log b for each fixed positive a and all sufficiently large b. -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a → ∀ᶠ b in Filter.atTop, ∀ t : ℕ, b ≤ t → b ^ 2 < t + b / a →
    ∃ x p : ℕ, t < x ∧ x ≤ t + b / a ∧ b < p ∧ p.Prime ∧ p ∣ x ∧ ¬ p ^ 2 ∣ x

lemma unique_multiple {m n p x y : ℕ} (hsize : n ≤ p ∨ m + n < 2 * p)
    (hx : x ∈ Finset.Ioc m (m + n)) (hy : y ∈ Finset.Ioc m (m + n))
    (hpx : p ∣ x) (hpy : p ∣ y) : x = y := by
  have impossible (u v : ℕ) (hu : m < u) (hv : v ≤ m + n) (huv : u < v)
      (hpu : p ∣ u) (hpv : p ∣ v) : False := by
    have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt huv) (Nat.dvd_sub hpv hpu)
    have hlo := Nat.le_of_dvd (by omega : 0 < u) hpu
    omega
  obtain ⟨hxl, hxr⟩ := Finset.mem_Ioc.mp hx
  obtain ⟨hyl, hyr⟩ := Finset.mem_Ioc.mp hy
  rcases lt_trichotomy x y with h | h | h
  · exact (impossible x y hxl hyr h hpx hpy).elim
  · exact h
  · exact (impossible y x hyl hxr h hpy hpx).elim

lemma transfer_factor {m n p x : ℕ} (hsize : n ≤ p ∨ m + n < 2 * p)
    (hx : x ∈ Finset.Ioc m (m + n)) (hp : p.Prime) (hd : p ∣ x) (hsq : ¬ p ^ 2 ∣ x) :
    p ∣ (∏ y ∈ Finset.Ioc m (m + n), y) ∧ ¬ p ^ 2 ∣ (∏ y ∈ Finset.Ioc m (m + n), y) := by
  let s := Finset.Ioc m (m + n)
  have hrest : ¬ p ∣ ∏ y ∈ s.erase x, y := by
    intro h
    obtain ⟨y, hy, hpy⟩ := (hp.prime.dvd_finsetProd_iff (fun z : ℕ => z)).mp h
    obtain ⟨hne, hym⟩ := Finset.mem_erase.mp hy
    exact hne (unique_multiple hsize hym hx hpy hd)
  have hcop := (hp.coprime_iff_not_dvd.mpr hrest).pow_left 2
  change p ∣ (∏ y ∈ s, y) ∧ ¬ p ^ 2 ∣ (∏ y ∈ s, y)
  rw [← Finset.mul_prod_erase s (fun y : ℕ => y) hx]
  exact ⟨dvd_mul_of_dvd_left hd _, fun h => hsq (hcop.dvd_of_dvd_mul_right h)⟩
end OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1
end
-- STEP Erdos137.erdos_137.variants.multiple_powerful_factors.R1.H1
example : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1.H1 := by
  unfold OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos137.erdos_137.variants.multiple_powerful_factors.R1.H1
-- END Erdos137.erdos_137.variants.multiple_powerful_factors.R1

-- BEGIN Erdos137.erdos_137.variants.perfect_power.R1
section

namespace OMA.R_Erdos137_erdos_137_variants_perfect_power_R1

open Finset

-- Two consecutive positive integers are coprime. If their product
-- is an lth power, both are lth powers, which cannot be consecutive.
def H1 : Prop :=
  ∀ (n x l : ℕ), 2 ≤ l → (∏ m ∈ Ioc n (n + 2), m) ≠ x ^ l

-- Below the least prime at least k, Bertrand's postulate provides
-- a prime that occurs exactly once in the product.
def H2 : Prop :=
  ∀ (k n : ℕ), 3 ≤ k → (¬ ∃ q : ℕ, k ≤ q ∧ q ≤ n + k ∧ q.Prime) →
    ∃ p : ℕ, p.Prime ∧ (∏ m ∈ Ioc n (n + k), m).factorization p = 1

-- Erdős and Selfridge, Theorem 2. A prime at least k has
-- multiplicity that is not divisible by l.
def H3 : Prop :=
  ∀ (k n l : ℕ), 3 ≤ k → 2 ≤ l → (∃ q : ℕ, k ≤ q ∧ q ≤ n + k ∧ q.Prime) →
    ∃ p : ℕ, k ≤ p ∧ p.Prime ∧ ¬ l ∣ (∏ m ∈ Ioc n (n + k), m).factorization p
end OMA.R_Erdos137_erdos_137_variants_perfect_power_R1
end
-- STEP Erdos137.erdos_137.variants.perfect_power.R1.H1
example : OMA.R_Erdos137_erdos_137_variants_perfect_power_R1.H1 := by
  unfold OMA.R_Erdos137_erdos_137_variants_perfect_power_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos137.erdos_137.variants.perfect_power.R1.H1
-- STEP Erdos137.erdos_137.variants.perfect_power.R1.H2
example : OMA.R_Erdos137_erdos_137_variants_perfect_power_R1.H2 := by
  unfold OMA.R_Erdos137_erdos_137_variants_perfect_power_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos137.erdos_137.variants.perfect_power.R1.H2
-- END Erdos137.erdos_137.variants.perfect_power.R1

-- BEGIN Erdos137.erdos_137.variants.perfect_power.R1.H3.R1
section

namespace OMA.R_Erdos137_erdos_137_variants_perfect_power_R1_H3_R1

open Finset

-- The square case of Erdős and Selfridge, Theorem 2, Section 3.
def H1 : Prop :=
  ∀ (k n : ℕ), 3 ≤ k → k < n →
    ∃ p : ℕ, k ≤ p ∧ p.Prime ∧ ¬ 2 ∣ (∏ m ∈ Ioc n (n + k), m).factorization p

-- The odd prime exponent case of Erdős and Selfridge, Theorem 2, Section 2.
def H2 : Prop :=
  ∀ (k n l : ℕ), 3 ≤ k → k < n → l.Prime → 2 < l →
    ∃ p : ℕ, k ≤ p ∧ p.Prime ∧ ¬ l ∣ (∏ m ∈ Ioc n (n + k), m).factorization p

lemma multiplicity_one_of_large_prime (n k p : ℕ) (hp : p.Prime)
    (hMem : p ∈ Ioc n (n + k)) (hLarge : n + k < 2 * p) :
    (∏ m ∈ Ioc n (n + k), m).factorization p = 1 := by
  have hNonzero : ∀ m ∈ Ioc n (n + k), m ≠ 0 := by
    intro m hm
    have hLower := (mem_Ioc.mp hm).1
    omega
  rw [Nat.factorization_prod hNonzero, Finsupp.finsetSum_apply, Finset.sum_eq_single p]
  · exact hp.factorization_self
  · intro m hm hne
    apply Nat.factorization_eq_zero_of_not_dvd
    rintro ⟨a, ha⟩
    have hUpper := (mem_Ioc.mp hm).2
    have hSmall : a < 2 := by
      by_contra! hTwo
      have hMul := Nat.mul_le_mul_left p hTwo
      omega
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact hNonzero m hm (by simpa using ha)
    · exact hne (by simpa using ha)
  · intro hMissing
    exact (hMissing hMem).elim
end OMA.R_Erdos137_erdos_137_variants_perfect_power_R1_H3_R1
end
-- STEP Erdos137.erdos_137.variants.perfect_power.R1.H3.R1.H1
example : OMA.R_Erdos137_erdos_137_variants_perfect_power_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos137_erdos_137_variants_perfect_power_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos137.erdos_137.variants.perfect_power.R1.H3.R1.H1
-- STEP Erdos137.erdos_137.variants.perfect_power.R1.H3.R1.H2
example : OMA.R_Erdos137_erdos_137_variants_perfect_power_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos137_erdos_137_variants_perfect_power_R1_H3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos137.erdos_137.variants.perfect_power.R1.H3.R1.H2
-- END Erdos137.erdos_137.variants.perfect_power.R1.H3.R1

-- BEGIN Erdos138.erdos_138.variants.quotient.R1
section

/-!
Reduction `Erdos138.erdos_138.variants.quotient.R1` of Erdős Problem 138 quotient
(USD 500 open Erdős prize problem: does `W(k + 1) / W(k) -> infinity`?).
Credit: @B221393

- `H1`: Van der Waerden existence and positivity for 2-colorings: for every `k >= 1`,
  `monoAP_guarantee_set 2 k` is nonempty and `1 <= W k`.
- `H2`: Coloring-blowup step (the open combinatorial heart of the USD 500 problem):
  for every amplification factor `M`, for all sufficiently large `k`, any `k`-AP-free
  2-coloring of `[1, W(k) - 1]` can be blown up to a `(k + 1)`-AP-free 2-coloring of
  `[1, M * W(k)]`.
- `main`: Unconditionally proves restriction monotonicity (`coloring_restrict_avoid`),
  extracts an extremal `k`-AP-free 2-coloring of `[1, W(k) - 1]` from the `sInf`
  definition of `W(k)`, applies `H2` to deduce `M * W(k) < W(k + 1)`, and concludes
  `Filter.atTop.Tendsto (fun k => (W (k + 1) : Q) / W k) Filter.atTop`.
-/

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R1

/-- Van der Waerden existence and positivity for 2 colors: for every `k >= 1`, a guaranteeing
interval exists and `1 <= W k`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (Erdos138.monoAP_guarantee_set 2 k).Nonempty ∧ 1 ≤ Erdos138.W k

/-- Coloring-blowup core of Erdős Problem 138 quotient: for every factor `M`, for all
sufficiently large `k`, the existence of a `k`-AP-free 2-coloring of `[1, W(k) - 1]` yields
a `(k + 1)`-AP-free 2-coloring of `[1, M * W(k)]`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (∃ c : Finset.Icc 1 (Erdos138.W k - 1) → Fin 2, ¬ ContainsMonoAPofLength c k) →
    ∃ c' : Finset.Icc 1 (M * Erdos138.W k) → Fin 2, ¬ ContainsMonoAPofLength c' (k + 1)

lemma coloring_restrict_avoid {N M r : ℕ} (hNM : N ≤ M)
    (c' : Finset.Icc 1 M → Fin 2) (havoid : ¬ ContainsMonoAPofLength c' r) :
    ∃ c : Finset.Icc 1 N → Fin 2, ¬ ContainsMonoAPofLength c r := by
  let ι : Finset.Icc 1 N → Finset.Icc 1 M := fun x =>
    ⟨x.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp x.2).1, le_trans (Finset.mem_Icc.mp x.2).2 hNM⟩⟩
  refine ⟨fun x => c' (ι x), ?_⟩
  rintro ⟨col, ap, hap, hcol⟩
  apply havoid
  refine ⟨col, ι '' ap, ?_, ?_⟩
  · convert hap using 1
    ext z
    simp only [Set.mem_image, ι]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp x.2).1,
        le_trans (Finset.mem_Icc.mp x.2).2 hNM⟩⟩, ⟨x, hx, rfl⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hcol x hx
end OMA.R_Erdos138_erdos_138_variants_quotient_R1
end
-- STEP Erdos138.erdos_138.variants.quotient.R1.H1
example : OMA.R_Erdos138_erdos_138_variants_quotient_R1.H1 := by
  unfold OMA.R_Erdos138_erdos_138_variants_quotient_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos138.erdos_138.variants.quotient.R1.H1
-- END Erdos138.erdos_138.variants.quotient.R1

-- BEGIN Erdos141.erdos_141.R1
section

-- Reduction Erdos141.erdos_141.R1 of Erdős Problem 141
-- Credit: @rickmanelius
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 141: consecutive primes in arithmetic progression, the first four lengths

The target asks, for every `k ≥ 3`, for `k` consecutive primes forming an arithmetic
progression. Consecutive primes are written through `Nat.nth Nat.Prime`, so a witness must also
pin down the index of its first term.

Proved below, with no hypothesis:

* `count_step`: if `q` is the next prime after the prime `p`, then the prime count up to `q`
  exceeds the prime count up to `p` by one.
* `cpap`, a certificate lemma: if `p + n d` is prime for every `n < k` and every number strictly
  between two consecutive terms is composite, then the terms are `k` consecutive primes in
  arithmetic progression. The index of the first term is the number of primes below `p`, and
  `Nat.nth_count` identifies each term with the prime of the right index, so no prime count has
  to be computed.
* the cases `k = 3, 4, 5, 6`, with the progressions `3, 5, 7`, then `251 + 6 n`, then
  `9843019 + 30 n` and `121174811 + 30 n`; primality of the terms and compositeness of every
  number in the gaps are checked by `norm_num`.

Progressions of consecutive primes are known for every length up to `10` (the longest found by
large computer searches), while length `11` is open. The two hypotheses split what is left
along this line; each is a special case of the target.

* `H1`: lengths `7` to `10`, the range settled by computation.
* `H2`: every length `k ≥ 11`, the open range.
-/

namespace OMA.R_Erdos141_erdos_141_R1

open Nat Erdos141

/-- Lengths `7` to `10`: there are `k` consecutive primes in arithmetic progression. -/
def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → k ≤ 10 → ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k

/-- Every length `k ≥ 11`: there are `k` consecutive primes in arithmetic progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k

/-- If `q` is the next prime after the prime `p`, the prime count goes up by one. -/
lemma count_step {p q : ℕ} (hp : p.Prime) (hpq : p < q)
    (hgap : ∀ m, p < m → m < q → ¬ m.Prime) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  have h1 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
    rw [Nat.count_succ, if_pos hp]
  have h2 : Nat.count Nat.Prime q = Nat.count Nat.Prime (p + 1) +
      Nat.count (fun k => Nat.Prime (p + 1 + k)) (q - (p + 1)) := by
    rw [← Nat.count_add]
    congr 1
    omega
  have h3 : Nat.count (fun k => Nat.Prime (p + 1 + k)) (q - (p + 1)) = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    exact hgap _ (by omega) (by omega)
  rw [h2, h1, h3]

/-- Certificate: `k` primes `p + n d` with only composites strictly between consecutive terms
are `k` consecutive primes in arithmetic progression. -/
lemma cpap {p d k : ℕ} (hd : 0 < d) (hprime : ∀ n < k, (p + n * d).Prime)
    (hgap : ∀ n, n + 1 < k → ∀ m, p + n * d < m → m < p + (n + 1) * d → ¬ m.Prime) :
    ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k := by
  have hcount : ∀ n < k, Nat.count Nat.Prime (p + n * d) = Nat.count Nat.Prime p + n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : p + n * d < p + (n + 1) * d := by nlinarith
      rw [count_step (hprime n (by omega)) hlt (hgap n hn), ih (by omega)]
      omega
  set s : Set ℕ := {x | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < (k : ℕ∞), p + n • d = x} with hs
  have hinj : Function.Injective (fun n : ℕ => p + n * d) := by
    intro a b hab
    have : a * d = b * d := by simpa using hab
    exact Nat.eq_of_mul_eq_mul_right hd this
  have hsF : s = ((Finset.range k).image (fun n : ℕ => p + n * d) : Set ℕ) := by
    ext x
    simp only [hs, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio, smul_eq_mul, Nat.cast_lt]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn, rfl⟩
  have hcard : ENat.card s = (k : ℕ∞) := by
    rw [hsF]
    change Set.encard _ = _
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
      Finset.card_range]
  refine ⟨s, ⟨p, d, hcard, rfl⟩, ⟨Nat.count Nat.Prime p, hcard, ?_⟩⟩
  ext x
  simp only [hs, Set.mem_ofPred_eq, smul_eq_mul]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hn' : n < k := by exact_mod_cast hn
    refine ⟨n, hn, ?_⟩
    rw [← hcount n hn', Nat.nth_count (hprime n hn')]
  · rintro ⟨n, hn, rfl⟩
    have hn' : n < k := by exact_mod_cast hn
    refine ⟨n, hn, ?_⟩
    rw [← hcount n hn', Nat.nth_count (hprime n hn')]

/-- Length `3`: the primes `3, 5, 7`. -/
lemma case3 : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 3 := by
  apply cpap (p := 3) (d := 2) (by norm_num)
  · intro n hn
    interval_cases n <;> norm_num
  · intro n hn m h1 h2
    have hn' : n < 2 := by omega
    interval_cases n <;> (norm_num at h1 h2; interval_cases m; norm_num)

/-- Length `4`: the primes `251, 257, 263, 269`. -/
lemma case4 : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 4 := by
  apply cpap (p := 251) (d := 6) (by norm_num)
  · intro n hn
    interval_cases n <;> norm_num
  · intro n hn m h1 h2
    have hn' : n < 3 := by omega
    interval_cases n <;> (norm_num at h1 h2; interval_cases m <;> norm_num)

/-- Length `5`: the primes `9843019 + 30 n` for `n < 5`. -/
lemma case5 : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 5 := by
  apply cpap (p := 9843019) (d := 30) (by norm_num)
  · intro n hn
    interval_cases n <;> norm_num
  · intro n hn m h1 h2
    have hn' : n < 4 := by omega
    interval_cases n <;> (norm_num at h1 h2; interval_cases m <;> norm_num)

/-- Length `6`: the primes `121174811 + 30 n` for `n < 6`. -/
lemma case6 : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 6 := by
  apply cpap (p := 121174811) (d := 30) (by norm_num)
  · intro n hn
    interval_cases n <;> norm_num
  · intro n hn m h1 h2
    have hn' : n < 5 := by omega
    interval_cases n <;> (norm_num at h1 h2; interval_cases m <;> norm_num)
end OMA.R_Erdos141_erdos_141_R1
end
-- STEP Erdos141.erdos_141.R1.H1
example : OMA.R_Erdos141_erdos_141_R1.H1 := by
  unfold OMA.R_Erdos141_erdos_141_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos141.erdos_141.R1.H1
-- END Erdos141.erdos_141.R1

-- BEGIN Erdos141.erdos_141.R1.H2.R1
section

namespace OMA.R_Erdos141_erdos_141_R1_H2_R1
open Erdos141

def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∃ p d : ℕ, 0 < d ∧
    (∀ n < k, (p + n * d).Prime) ∧
    (∀ n, n + 1 < k → ∀ m, p + n * d < m → m < p + (n + 1) * d → ¬ m.Prime)

def H2 : Prop :=
  ∀ {p d k : ℕ}, 0 < d →
    (∀ n < k, (p + n * d).Prime) →
    (∀ n, n + 1 < k → ∀ m, p + n * d < m → m < p + (n + 1) * d → ¬ m.Prime) →
    ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k
end OMA.R_Erdos141_erdos_141_R1_H2_R1
end
-- STEP Erdos141.erdos_141.R1.H2.R1.H2
example : OMA.R_Erdos141_erdos_141_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos141_erdos_141_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos141.erdos_141.R1.H2.R1.H2
-- END Erdos141.erdos_141.R1.H2.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R1
section

/-!
# Quantitative arithmetic-progression bounds implying the logarithmic little-o bound

The three-term case uses the quantitative Roth theorem of Kelley and Meka. The longer
progressions require a separate estimate. A positive power saving over the logarithm
suffices in each case.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- The logarithmic power saving for three-term progression-free sets. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r 3 N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

/-- A logarithmic power saving for each fixed progression length at least four. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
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
end OMA.R_Erdos142_erdos_142_variants_lower_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R1.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R1.H1
-- END Erdos142.erdos_142.variants.lower.R1

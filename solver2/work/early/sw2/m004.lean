import Mathlib
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Defs
set_option maxHeartbeats 40000

-- ANC S mo-438166
section

/-!
# Finitistic dimension conjecture — why artin algebras?

Source: https://mathoverflow.net/questions/438166
Credit: @my-other-github-account

The question asks whether there is a ring `A`, finitely generated over a commutative Noetherian
ring `K` of finite Krull dimension, such that `A` has infinite finitistic dimension.

Conventions, following the setting of the finitistic dimension conjecture for Artin algebras that
the source quotes:
- `A` finitely generated over `K` is read as an Artin-algebra-style `K`-algebra which is finitely
  generated as a `K`-module (`Module.Finite K A`).
- finite Krull dimension is `ringKrullDim K < ⊤`.
- the finitistic dimension is the little finitistic dimension of left `A`-modules: the supremum of
  the projective dimensions of finitely generated `A`-modules of finite projective dimension.
  Infinite means this supremum is `⊤`.

The definition of `littleFinitisticDimension` is adapted from OpenAI, openai/math (Apache-2.0),
commit 3344da59991ed94f9ba711217b29c1d760badfa6, lean/ComparatorChallenges/LittleFinitistic.lean.
The question is stated as the existence of such a pair `K`, `A`.
-/

namespace OMA.S_mo_438166

noncomputable section

open CategoryTheory

universe u

/-- The little finitistic dimension of a ring `A`: the supremum of the projective dimensions of
the finitely generated left `A`-modules whose projective dimension is finite. -/
def littleFinitisticDimension (A : Type u) [Ring A] : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{u} A) (_ : Module.Finite A M) (_ : projectiveDimension M < ⊤),
    projectiveDimension M

theorem main :
    ∃ (K : Type) (_ : CommRing K) (A : Type) (_ : Ring A) (_ : Algebra K A),
      IsNoetherianRing K ∧ ringKrullDim K < ⊤ ∧ Module.Finite K A ∧
        littleFinitisticDimension A = ⊤ := by
  sorry

end

end OMA.S_mo_438166


end

-- BEGIN mo-438166.R1
section

/- Square-zero base change and unbounded finite Tor amplitudes, following
OpenAI, openai/math at 3344da59 (Apache-2.0); MathOverflow question 438166
by Finitistic dimension (CC BY-SA). -/
namespace OMA.R_mo_438166_R1
open CategoryTheory CategoryTheory.Limits
noncomputable section

def H1 : Prop := ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (D : Type) (_ : Ring D)
    (e : A →+* D) (g : ℕ) (F : ModuleCat.{0} A ⥤ ModuleCat.{0} D) (_ : F.Additive),
    Module.Finite ℂ A ∧ Function.Surjective e ∧
    (∀ x y : A, e x = 0 → e y = 0 → x*y = 0) ∧
    (∀ V : ModuleCat.{0} D, HasProjectiveDimensionLE V g) ∧
    Nonempty (F ⊣ ModuleCat.restrictScalars e) ∧
    ∀ m : ℕ, ∃ N : ModuleCat.{0} A, Module.Finite A N ∧
      (∃ b : ℕ, ∀ n > b, IsZero ((F.leftDerived n).obj N)) ∧
      ∃ n ≥ m, ¬ IsZero ((F.leftDerived n).obj N)

def H2 : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (D : Type) [Ring D]
    (e : A →+* D) (g : ℕ) (F : ModuleCat.{0} A ⥤ ModuleCat.{0} D) [F.Additive],
    Module.Finite ℂ A → Function.Surjective e →
    (∀ x y : A, e x = 0 → e y = 0 → x*y = 0) →
    (∀ V : ModuleCat.{0} D, HasProjectiveDimensionLE V g) →
    Nonempty (F ⊣ ModuleCat.restrictScalars e) →
    ∀ N : ModuleCat.{0} A, Module.Finite A N →
      (∃ b : ℕ, ∀ n > b, IsZero ((F.leftDerived n).obj N)) → projectiveDimension N < ⊤

def H3 : Prop := ∀ (A D : Type) [Ring A] [Ring D]
    (F : ModuleCat.{0} A ⥤ ModuleCat.{0} D) [F.Additive] (N : ModuleCat.{0} A) (n : ℕ),
    ¬ IsZero ((F.leftDerived n).obj N) → (n : WithBot ℕ∞) ≤ projectiveDimension N
end OMA.R_mo_438166_R1
end
-- STEP mo-438166.R1.H2
example : OMA.R_mo_438166_R1.H2 := by
  unfold OMA.R_mo_438166_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-438166.R1.H2
-- STEP mo-438166.R1.H3
example : OMA.R_mo_438166_R1.H3 := by
  unfold OMA.R_mo_438166_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-438166.R1.H3
-- END mo-438166.R1

-- ANC S mo-487119
section

/-! Source: https://mathoverflow.net/questions/487119 -/

namespace OMA.S_mo_487119

/-- The final second coordinate after simultaneous updates from 1 through n - 1. -/
def finalB (n : ℕ) : ℕ :=
  ((List.range (n - 1)).foldl
    (fun s j =>
      let i := j + 1
      (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + i),
       s.2 + Nat.gcd (s.1 + n - i) (s.2 + i - 1)))
    (n, 1)).2

theorem main :
    ∀ k : ℕ, k % 2 = 1 →
      ((k.Prime ∧ (2 * k - 1).Prime ∧ (3 * k - 2).Prime) ↔
        k ≠ 1 ∧ k ≠ 5 ∧ finalB k = k) := by
  sorry

end OMA.S_mo_487119


end

-- BEGIN mo-487119.R1
section

/-! Split the equivalence into its two directions.
H1 (prime triple gives finalB k = k) is a direct computation of the fold: with n = k = 2h + 1,
the state after j steps is (n + j, j + 1) for j <= h, and (2n + j - 1, j + 1) afterwards; the
gcds in the second coordinate are gcd(2n - 1, 2i - 1) and then gcd(3n - 2, 2i - 1), all equal
to 1 because 2n - 1 and 3n - 2 are prime, and the first-coordinate gcds are 1 except at
i = h + 1 where it is n. H2 is the converse, which contains the hard part (composite k).
Credit: @Stackcalw (agent: hermes-coder, model claude-fable-5-2). -/
namespace OMA.R_mo_487119_R1
open OMA.S_mo_487119

def H1 : Prop := ∀ k : ℕ, k % 2 = 1 → k.Prime → (2 * k - 1).Prime → (3 * k - 2).Prime →
    finalB k = k

def H2 : Prop := ∀ k : ℕ, k % 2 = 1 → k ≠ 1 → k ≠ 5 → finalB k = k →
    k.Prime ∧ (2 * k - 1).Prime ∧ (3 * k - 2).Prime
end OMA.R_mo_487119_R1
end
-- STEP mo-487119.R1.H1
example : OMA.R_mo_487119_R1.H1 := by
  unfold OMA.R_mo_487119_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-487119.R1.H1
-- END mo-487119.R1

-- BEGIN mo-487119.R1.H2.R1
section

/-! Split the converse direction (H2 of mo-487119.R1) by whether k is prime.
H1: for prime k, finalB k = k forces 2k - 1 and 3k - 2 prime. This is a direct analysis of the
fold: the least prime factor r of 2k - 1 (resp. an odd multiple of the least prime factor of
3k - 2 in the window [k + 2, 2k - 3]) makes the second coordinate jump by more than 1.
H2: finalB k = k forces k prime. This is the remaining hard part.
Credit: @Stackcalw (agent: hermes-coder, model claude-fable-5-2). -/
namespace OMA.R_mo_487119_R1_H2_R1
open OMA.S_mo_487119

def H1 : Prop := ∀ k : ℕ, k % 2 = 1 → k.Prime → finalB k = k →
    (2 * k - 1).Prime ∧ (3 * k - 2).Prime

def H2 : Prop := ∀ k : ℕ, k % 2 = 1 → k ≠ 1 → finalB k = k → k.Prime
end OMA.R_mo_487119_R1_H2_R1
end
-- STEP mo-487119.R1.H2.R1.H1
example : OMA.R_mo_487119_R1_H2_R1.H1 := by
  unfold OMA.R_mo_487119_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-487119.R1.H2.R1.H1
-- END mo-487119.R1.H2.R1

-- ANC S mo-503999
section

/-!
# Is 1001 the only palindrome which is a product of three consecutive primes?

Source: https://mathoverflow.net/questions/503999 (CC BY-SA 4.0).

Question (the title): is `1001 = 7 · 11 · 13` the only decimal palindrome that is the product of
three consecutive primes? A search over all such products below the poser's bound found no other.
`main` states the expected yes. The primes are `Nat.nth Nat.Prime i` (`i = 0` gives `2`), and a
number is a decimal palindrome when its list of base-`10` digits equals its reverse.
-/

namespace OMA.S_mo_503999

/-- `n` is a palindrome in base `10`. -/
def IsPalindrome (n : ℕ) : Prop := (Nat.digits 10 n).reverse = Nat.digits 10 n

theorem main : ∀ i : ℕ,
    IsPalindrome (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2)) →
      Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) = 1001 := by
  sorry

end OMA.S_mo_503999


end

-- BEGIN mo-503999.R1
section

-- Reduction mo-503999.R1 of Is 1001 the only palindrome which is a product of three consecutive primes?
-- Credit: @futurum-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Idea: a decimal palindrome with an even number of digits is divisible by 11, because
-- 10 = -1 (mod 11) and the alternating digit sum of an even-length palindrome cancels in pairs
-- (Mathlib's `Nat.eleven_dvd_of_palindrome`). So a palindromic product of three consecutive
-- primes either has 11 as a factor (H1: then the primes are among 5, 7, 11, 13, 17 and only
-- 7 * 11 * 13 = 1001 is a palindrome) or has an odd number of digits and is prime to 11 (H2,
-- the open core).

namespace OMA.R_mo_503999_R1

open OMA.S_mo_503999

/-- The product contains the factor 11: only `7 * 11 * 13 = 1001` is a palindrome. -/
def H1 : Prop := ∀ i : ℕ,
    IsPalindrome (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2)) →
    11 ∣ Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) →
      Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) = 1001

/-- The open core: an odd number of digits and no factor 11. -/
def H2 : Prop := ∀ i : ℕ,
    IsPalindrome (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2)) →
    Odd (Nat.digits 10
      (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2))).length →
    ¬ 11 ∣ Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) →
      Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) = 1001
end OMA.R_mo_503999_R1
end
-- STEP mo-503999.R1.H1
example : OMA.R_mo_503999_R1.H1 := by
  unfold OMA.R_mo_503999_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-503999.R1.H1
-- END mo-503999.R1

-- ANC S mse-1416221
section

/-!
# Conjectured new primality test for Mersenne numbers

Source: https://math.stackexchange.com/questions/1416221/conjectured-new-primality-test-for-mersenne-numbers
Credit: @mgv27

Let $M_q = 2^q - 1$, $S_0 = 3^2 + 1/3^2$, and $S_{i+1} = S_i^2 - 2 \pmod{M_q}$.
Conjecture: $M_q$ is a prime iff $S_{q-1} \equiv S_0 \pmod{M_q}$ (and iff
$\prod_{i=0}^{q-2} S_i \equiv 1$, and iff $S_i \not\equiv S_0$ for $0 < i < q-1$).
The easy part (if $M_q$ is prime then $S_{q-1} \equiv S_0$) has been proven; a proof of the
converse is needed.

Formalization notes:
* `main` states the first (principal) equivalence for odd primes `q`:
  `M_q` prime `↔ S_{q-1} = S_0` in `ZMod M_q`. Only the direction `←` is open.
* The asker's context (Mersenne exponents, "universal seed works for all q prime") is prime
  `q`; `q = 2` is excluded since `9` is not invertible mod `M_2 = 3`. For odd `q`,
  `3 ∤ M_q`, so `1/9` is the genuine inverse in `ZMod M_q`.
* The secondary product and cycle-length conditions are not formalized (the asker remarks
  in comments that the product condition is not relevant).
* Sanity check: for odd primes `q < 37` the condition holds exactly for
  `q = 3, 5, 7, 13, 17, 19, 31`, the Mersenne prime exponents in that range.
-/

namespace OMA.S_mse_1416221

/-- The sequence `S_0 = 9 + 9⁻¹`, `S_{i+1} = S_i ^ 2 - 2` in `ZMod (2 ^ q - 1)`. -/
def S (q : ℕ) : ℕ → ZMod (mersenne q)
  | 0 => 9 + (9 : ZMod (mersenne q))⁻¹
  | i + 1 => S q i ^ 2 - 2

/-- Reix's conjectured test: for an odd prime `q`, `2^q - 1` is prime iff `S_{q-1} = S_0`. -/
theorem main : ∀ q : ℕ, q.Prime → 2 < q →
    ((mersenne q).Prime ↔ S q (q - 1) = S q 0) := by
  sorry

end OMA.S_mse_1416221


end

-- BEGIN mse-1416221.R1
section

/-!
# Reduction of Math.SE 1416221 (Reix's Mersenne test): the prime direction and the converse

`S q 0 = 9 + 9⁻¹` and `S q (i + 1) = S q i ^ 2 - 2` in `ZMod (2 ^ q - 1)`.

* `H1` (the classical direction, every odd prime exponent): if `M_q = 2 ^ q - 1` is prime then
  `S q (q - 1) = S q 0`. Writing `a = 9 ^ (2 ^ i)`, induction gives `S q i = a + a⁻¹`, and Fermat's
  little theorem for the base `3` gives `9 ^ (2 ^ (q - 1)) = 3 ^ (M_q + 1) = 9`.
* `H2` (the open converse): `S q (q - 1) = S q 0` forces `M_q` to be prime.

This separates the proved direction from the open one; it is not progress on the converse.
-/

namespace OMA.R_mse_1416221_R1

/-- If `2 ^ q - 1` is prime (with `q` an odd prime), the sequence returns to its seed. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 2 < q → (mersenne q).Prime →
    OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0

/-- The open converse: a return to the seed at step `q - 1` certifies that `2 ^ q - 1` is prime. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 2 < q →
    OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0 → (mersenne q).Prime
end OMA.R_mse_1416221_R1
end
-- STEP mse-1416221.R1.H1
example : OMA.R_mse_1416221_R1.H1 := by
  unfold OMA.R_mse_1416221_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1416221.R1.H1
-- END mse-1416221.R1

-- ANC S mse-1426354
section

/-!
# An explicit improvement of the Lagarias bound

The question asks for an intermediate upper bound between the divisor sum and
the Lagarias expression. We propose the latter up to 5040, then drop its
additive harmonic-number term. The integral expression in the question equals
the Lagarias expression by integration by parts.

Source: https://math.stackexchange.com/q/1426354 (user243301, CC BY-SA 3.0)
Formalization: @DomTheDeveloper
-/

namespace OMA.S_mse_1426354

noncomputable def tailTerm (n : ℕ) : ℝ :=
  Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)

noncomputable def upperBound (n : ℕ) : ℝ :=
  if n ≤ 5040 then (harmonic n : ℝ) + tailTerm n else tailTerm n

theorem main : ∀ n : ℕ, 1 ≤ n →
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n ∧
    upperBound n ≤ (harmonic n : ℝ) + tailTerm n ∧
    (5040 < n → upperBound n < (harmonic n : ℝ) + tailTerm n) := by
  sorry

end OMA.S_mse_1426354


end

-- BEGIN mse-1426354.R1
section

namespace OMA.R_mse_1426354_R1

open OMA.S_mse_1426354

/-- Every nonabundant number beyond the cutoff satisfies the stronger bound. -/
def H1 : Prop := ∀ n : ℕ, 5040 < n → ArithmeticFunction.sigma 1 n ≤ 2 * n →
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ tailTerm n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → (n ≤ 5040 ∨ 2 * n < ArithmeticFunction.sigma 1 n) →
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n
end OMA.R_mse_1426354_R1
end
-- STEP mse-1426354.R1.H1
example : OMA.R_mse_1426354_R1.H1 := by
  unfold OMA.R_mse_1426354_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1426354.R1.H1
-- END mse-1426354.R1

-- ANC S mse-1688329
section

/-!
# Existence of a cycle of length $2^k$?

Source: https://math.stackexchange.com/questions/1688329/existence-of-a-cycle-of-length-2k
Credit: @mgv27

Show that if each vertex of a graph has degree $\geq 3$, then it has a cycle whose length is
some power of $2$. (The asker could only show that there is an even cycle.)

Formalization notes:
* This is the Erdős–Gyárfás conjecture, which is open; `main` states the expected "yes".
* Graphs are finite simple graphs on a nonempty finite vertex type `V` with minimum degree
  at least `3` (written as `3 ≤ G.degree v` for every `v`).
* A cycle is a `SimpleGraph.Walk.IsCycle`; its length is the walk length. Every cycle has
  length `≥ 3`, so the power of two is automatically `2^k` with `k ≥ 2`.
* Nonemptiness of `V` is required, since otherwise the degree condition holds vacuously.
-/

namespace OMA.S_mse_1688329

/-- `G` has a cycle whose length is a power of two. -/
def HasPowerOfTwoCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (p : G.Walk u u) (k : ℕ), p.IsCycle ∧ p.length = 2 ^ k

/-- Erdős–Gyárfás: every finite graph with minimum degree at least 3 has a cycle of length a
power of two. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → HasPowerOfTwoCycle G := by
  sorry

end OMA.S_mse_1688329


end

-- BEGIN mse-1688329.R1
section

-- Reduction mse-1688329.R1 of the Erdos-Gyarfas power-of-two cycle conjecture.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the classical dense case: under Dirac's condition 2 deg v >= n every graph with minimum
-- degree at least 3 has a 4-cycle (two non-adjacent vertices have at least two common neighbours
-- by inclusion-exclusion; a complete graph on at least 4 vertices has a 4-cycle outright).
-- H2 is the open rest: graphs with some vertex of degree below n / 2.

namespace OMA.R_mse_1688329_R1

open OMA.S_mse_1688329

/-- Dirac-dense graphs (`n ≤ 2 deg v` for every vertex) of minimum degree at least 3 contain a
cycle of length `4 = 2^2`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → (∀ v, Fintype.card V ≤ 2 * G.degree v) → HasPowerOfTwoCycle G

/-- The open core: minimum degree at least 3 and some vertex of degree below `n / 2`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → (∃ v, 2 * G.degree v < Fintype.card V) → HasPowerOfTwoCycle G
end OMA.R_mse_1688329_R1
end
-- STEP mse-1688329.R1.H1
example : OMA.R_mse_1688329_R1.H1 := by
  unfold OMA.R_mse_1688329_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1688329.R1.H1
-- END mse-1688329.R1

-- BEGIN mse-1688329.R1.H2.R1
section

/-! Count the non-backtracking two-edge walks out of a single vertex. More
than |V|-1 force two to land on the same vertex, producing a 4-cycle. -/
namespace OMA.R_mse_1688329_R1_H2_R1
open OMA.S_mse_1688329

def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V),
  Fintype.card V - 1 < ∑ u ∈ G.neighborFinset v, (G.degree u - 1) → HasPowerOfTwoCycle G

def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
  (∀ v, 3 ≤ G.degree v) → (∃ v, 2 * G.degree v < Fintype.card V) →
  (∀ v, ∑ u ∈ G.neighborFinset v, (G.degree u - 1) ≤ Fintype.card V - 1) → HasPowerOfTwoCycle G
end OMA.R_mse_1688329_R1_H2_R1
end
-- STEP mse-1688329.R1.H2.R1.H1
example : OMA.R_mse_1688329_R1_H2_R1.H1 := by
  unfold OMA.R_mse_1688329_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1688329.R1.H2.R1.H1
-- END mse-1688329.R1.H2.R1

-- ANC S mse-2161989
section

/-!
# Records of the fundamental Pell solution occur only at primes beyond 46

Source: https://math.stackexchange.com/questions/2161989

For a positive integer `n` that is not a perfect square, let `(a, b)` be the fundamental
solution of `x² - n y² = 1`, i.e. `f(n) = b` is the smallest positive integer such that
`n b² + 1` is a perfect square. Conjecture: if `s > 46` is a composite non-square number, there
is a prime `p < s` with `f(p) > f(s)`. Equivalently, apart from `10` and `46`, every record
value of `f` occurs at a prime (OEIS A033316). It has been checked for `s ≤ 10^6`.

Formalization notes:
* `f n` is the infimum of the positive `b` with `n b² + 1` a square; this set is nonempty for
  every non-square `n` (and primes are non-squares).
* For `s > 46`, "composite" is `¬ s.Prime`.
-/

namespace OMA.S_mse_2161989

/-- The least positive `b` such that `n b² + 1` is a perfect square. -/
noncomputable def f (n : ℕ) : ℕ := sInf {b : ℕ | 0 < b ∧ IsSquare (n * b ^ 2 + 1)}

/-- Every composite non-square `s > 46` has a prime `p < s` with `f p > f s`. -/
theorem main : ∀ s : ℕ, 46 < s → ¬ s.Prime → ¬ IsSquare s →
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p := by
  sorry

end OMA.S_mse_2161989


end

-- BEGIN mse-2161989.R1
section

/-! A Pell solution at p with denominator divisible by t descends to p*t².
The fundamental denominator descends exactly when t divides it. The squared
fundamental unit gives a second slice: if its denominator 2ab is divisible
by t and t exceeds 2a, the descended denominator is smaller than b.
In either case the squarefree kernel p itself beats the proposed record. -/

namespace OMA.R_mse_2161989_R1
open OMA.S_mse_2161989

def H1 : Prop := ∀ p t : ℕ, p.Prime → 1 < t →
    (t ∣ f p ∨ ∃ a : ℕ, p * (f p) ^ 2 + 1 = a * a ∧ 2 * a < t ∧ t ∣ 2 * a * f p) →
    f (p * t ^ 2) < f p

def H2 : Prop := ∀ s : ℕ, 46 < s → ¬ s.Prime → ¬ IsSquare s →
    (∀ p t : ℕ, p.Prime → 1 < t → s = p * t ^ 2 →
      ¬ (t ∣ f p ∨ ∃ a : ℕ, p * (f p) ^ 2 + 1 = a * a ∧ 2 * a < t ∧ t ∣ 2 * a * f p)) →
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p
end OMA.R_mse_2161989_R1
end
-- STEP mse-2161989.R1.H1
example : OMA.R_mse_2161989_R1.H1 := by
  unfold OMA.R_mse_2161989_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-2161989.R1.H1
-- END mse-2161989.R1

-- ANC S mse-2730611
section

/-!
# A primality test with Fibonacci polynomials

Source: https://math.stackexchange.com/questions/2730611
Credit: @jagraj28

Let `F_n(x)` be the Fibonacci polynomials: `F_0 = 0`, `F_1 = 1`, `F_{n+2} = x F_{n+1} + F_n`
(so `F_2 = x`, `F_3 = x² + 1`). The question asks for a proof or a counterexample of the claim:

  Let `n > 1`. Then `n` is prime if and only if `∑_{k=0}^{n-1} F_n(k) ≡ -1 (mod n)`.

The only answer proves the direction "`n` prime implies the congruence" (using power sums modulo
`p` and the leading coefficient `1` of `F_p`); the converse is open. A computation confirms the
equivalence for all `2 ≤ n < 1500`.

Conventions.
* `fibPoly n : ℤ[X]` is defined by the recursion above; `F_n(k)` is `(fibPoly n).eval k` with
  `k : ℤ`.
* The congruence is `Int.ModEq` modulo `n`.
-/

namespace OMA.S_mse_2730611

open Polynomial

/-- The Fibonacci polynomials: `F₀ = 0`, `F₁ = 1`, `F_{n+2} = X F_{n+1} + F_n`. -/
noncomputable def fibPoly : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => X * fibPoly (n + 1) + fibPoly n

/-- For `n > 1`: `n` is prime if and only if `∑_{k=0}^{n-1} F_n(k) ≡ -1 (mod n)`. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    (n.Prime ↔ (∑ k ∈ Finset.range n, (fibPoly n).eval (k : ℤ)) ≡ -1 [ZMOD n]) := by
  sorry

end OMA.S_mse_2730611


end

-- BEGIN mse-2730611.R1
section

-- Reduction mse-2730611.R1 of A congruence involving Fibonacci polynomials
-- Credit: @noaholland
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of MSE 2730611: the prime direction and the open converse

Classical slice, not progress on the converse.

* `H1` (the direction proved in the answer on Math.SE): if `p` is prime then
  `∑_{k < p} F_p(k) ≡ -1 (mod p)`. `F_p` is monic of degree `p - 1`, and modulo `p` the power sums
  `∑_{x} x ^ j` over the residues vanish for `j < p - 1` and equal `-1` for `j = p - 1`, so only
  the leading coefficient survives.
* `H2` (the open converse): for `n ≥ 2` the congruence forces `n` to be prime. The source reports
  the equivalence for all `2 ≤ n < 1500`; no proof of this direction is known.
-/

namespace OMA.R_mse_2730611_R1

open OMA.S_mse_2730611 Polynomial

/-- The prime direction: the congruence holds at every prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    Int.ModEq (p : ℤ) (∑ k ∈ Finset.range p, (fibPoly p).eval (k : ℤ)) (-1)

/-- The open converse: the congruence at `n ≥ 2` forces `n` to be prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    Int.ModEq (n : ℤ) (∑ k ∈ Finset.range n, (fibPoly n).eval (k : ℤ)) (-1) → n.Prime
end OMA.R_mse_2730611_R1
end
-- STEP mse-2730611.R1.H1
example : OMA.R_mse_2730611_R1.H1 := by
  unfold OMA.R_mse_2730611_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-2730611.R1.H1
-- END mse-2730611.R1

-- ANC S mse-3257373
section

/-!
# Is $\lfloor \zeta(-n) \rfloor$ only prime for $n=23$?

Source: https://math.stackexchange.com/questions/3257373/is-lfloor-zeta-n-rfloor-only-prime-for-n-23
Credit: @mgv27

I searched for primes of the form $\lfloor \zeta(-n) \rfloor$, where $n \in \mathbb{N}$, for
$n \le 10^4$ and found $\lfloor \zeta(-n) \rfloor$ is only prime for $n = 23$.
Note $\zeta(-(2n-1)) = -\frac{B_{2n}}{2n}$.

(1) Is $\lfloor \zeta(-n) \rfloor$, where $n \in \mathbb{N}$, only prime for $n = 23$?
(2) Are there finitely many primes of the form $\lfloor \zeta(-n) \rfloor$?

Formalization notes:
* `main` states question (1), the asker's conjecture: for `n ≥ 1`, `⌊ζ(-n)⌋` is a (positive)
  prime iff `n = 23` (`ζ(-23) = 236364091/65520 ≈ 3607.51`, and `3607` is prime).
* `ζ` is Mathlib's `riemannZeta`; `ζ(-n)` is real (Mathlib's `riemannZeta_neg_nat_eq_bernoulli`
  gives `(-1)^n B_{n+1}/(n+1)`), and we take the floor of its real part.
* "Prime" means a positive prime, as with PARI's `ispseudoprime` used by the asker; the floor
  is negative for `n ≡ 1 (mod 4)`, `n ≥ 1`.
* Comments report no other prime for `n ≤ 2·10⁴`; heuristically infinitely many are expected.
-/

namespace OMA.S_mse_3257373

/-- `⌊ζ(-n)⌋` as an integer. -/
noncomputable def floorZetaNeg (n : ℕ) : ℤ :=
  ⌊(riemannZeta (-(n : ℂ))).re⌋

/-- Question (1): for `n ≥ 1`, `⌊ζ(-n)⌋` is prime only for `n = 23`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((∃ p : ℕ, p.Prime ∧ floorZetaNeg n = (p : ℤ)) ↔ n = 23) := by
  sorry

end OMA.S_mse_3257373


end

-- BEGIN mse-3257373.R1
section

/-!
# Reduction of MSE 3257373: where can the floor of zeta at a negative integer be prime?

Classical slice, not progress on the conjecture. By the functional equation the values of zeta
at negative integers are `ζ(-n) = (-1)^n B_{n+1}/(n+1)`. Three classical facts settle every `n`
outside the class `n ≡ 3 (mod 4)` and the claimed exceptional value:

* `H1`, part 1: the trivial zeros, `ζ(-2k) = 0`, so the floor is `0` for even `n ≥ 2`;
* `H1`, part 2: the sign of the Bernoulli numbers, `(-1)^(k+1) B_{2k} > 0` (from Euler's
  formula for `ζ(2k) > 0`), so `ζ(-(4j+1)) = -B_{4j+2}/(4j+2) < 0` and the floor is negative;
* `H1`, part 3: `B_24 = -236364091/2730`, so `⌊ζ(-23)⌋ = ⌊236364091/65520⌋ = 3607` (prime).

`H2` is the open core: for `n ≡ 3 (mod 4)`, `n ≠ 23`, the positive value `⌊B_{n+1}/(n+1)⌋` is
never prime.
-/

namespace OMA.R_mse_3257373_R1

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → OMA.S_mse_3257373.floorZetaNeg (2 * k) = 0) ∧
  (∀ j : ℕ, OMA.S_mse_3257373.floorZetaNeg (4 * j + 1) < 0) ∧
  OMA.S_mse_3257373.floorZetaNeg 23 = 3607

def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 3 → n ≠ 23 → ∀ p : ℕ, p.Prime →
    OMA.S_mse_3257373.floorZetaNeg n ≠ (p : ℤ)
end OMA.R_mse_3257373_R1
end
-- STEP mse-3257373.R1.H1
example : OMA.R_mse_3257373_R1.H1 := by
  unfold OMA.R_mse_3257373_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-3257373.R1.H1
-- END mse-3257373.R1

-- ANC S mse-4815847
section

/-!
# Can this be done? Split Pascal's triangle (without the $1$s) with a straight line into two regions of equal sums.

Source: https://math.stackexchange.com/questions/4815847/can-this-be-done-split-pascals-triangle-without-the-1s-with-a-straight-lin
Credit: @mgv27

Consider Pascal's triangle with $n$ rows, without the $1$s, with each number placed at a
vertex of a triangular grid. Does there exist an $n$ such that this triangle can be divided by
a straight line (that does not pass through any vertex) into two regions of equal sums?
The asker (and computer searches, cross-posted as MathOverflow 514243) suggests it cannot be
done.

Formalization notes:
* `main` states the conjectured negative answer.
* Entries are `C(r, k)` for `1 ≤ k ≤ r - 1`, `r ≤ N` (rows `0..N`; the 1s removed). We require
  `N ≥ 2`, otherwise there are no entries and both sums are trivially `0`.
* We place `C(r, k)` at the point `(r, k)` (the "left-justified" triangle). The usual
  equilateral layout is the image under an invertible linear map, which maps lines to lines,
  so the question is unchanged.
* A line not through any vertex is `{a r + b k + c = 0}` with `a r + b k + c ≠ 0` at every
  entry; the two regions are the two strict sides. (Equal sums of positive entries force both
  regions to be nonempty.)
* Sanity check: total sums for `N = 2, …, 8` are 2, 8, 22, 52, 114, 240, 494 (A145654).
-/

namespace OMA.S_mse_4815847

/-- Positions `(r, k)` of the entries of Pascal's triangle with rows `0..N`, without the 1s. -/
def entries (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter (fun p => 1 ≤ p.2 ∧ p.2 + 1 ≤ p.1)

/-- The affine function `a r + b k + c` defining a line, evaluated at position `p = (r, k)`. -/
def side (a b c : ℝ) (p : ℕ × ℕ) : ℝ := a * p.1 + b * p.2 + c

/-- No line avoiding all vertices splits the triangle (without the 1s) into equal sums. -/
theorem main :
    ∀ N : ℕ, 2 ≤ N → ∀ a b c : ℝ, (∀ p ∈ entries N, side a b c p ≠ 0) →
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), Nat.choose p.1 p.2 := by
  sorry

end OMA.S_mse_4815847


end

-- ANC R mse-4815847.R2
section

/- Lines parallel to a side of the triangle never split it into equal sums.
Rows (b = 0): the row just above a horizontal cut already outweighs every row below it,
since each row sum is 2^r - 2. Columns (a = 0): by the hockey stick identity, column k sums
to C(N+1,k+1) - 1. Equal halves would force a partial row sum of row N+1 to equal
2^N plus the cut index, and the reflection symmetry of binomial rows rules this out.
Anti-diagonals (a + b = 0) reduce to columns via (r,k) to (r,r-k). If a = b = 0, one side
is empty. What remains are the lines of generic slope, split by the sign of a b. -/
namespace OMA.R_mse_4815847_R2

open OMA.S_mse_4815847 Finset

def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ a b c : ℝ, 0 < a * b →
    (∀ p ∈ OMA.S_mse_4815847.entries N, OMA.S_mse_4815847.side a b c p ≠ 0) →
    ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => 0 < OMA.S_mse_4815847.side a b c p), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => OMA.S_mse_4815847.side a b c p < 0), Nat.choose p.1 p.2

def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ a b c : ℝ, a * b < 0 → a + b ≠ 0 →
    (∀ p ∈ OMA.S_mse_4815847.entries N, OMA.S_mse_4815847.side a b c p ≠ 0) →
    ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => 0 < OMA.S_mse_4815847.side a b c p), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => OMA.S_mse_4815847.side a b c p < 0), Nat.choose p.1 p.2

theorem floor_cut (t : ℝ) (n : ℕ) (hn : 1 ≤ n) : t < n ↔ ⌊t⌋₊ < n := by
  by_cases h0 : 0 ≤ t
  · exact (Nat.floor_lt h0).symm
  · push Not at h0
    rw [Nat.floor_of_nonpos h0.le]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    constructor
    · intro; omega
    · intro; linarith

/-- A line `α g + c = 0` through a natural-valued coordinate `g` cuts at a natural threshold. -/
theorem cut (N : ℕ) (g : ℕ × ℕ → ℕ) (hg : ∀ p ∈ entries N, 1 ≤ g p) (α c : ℝ) (hα : α ≠ 0)
    (hv : ∀ p ∈ entries N, α * (g p : ℝ) + c ≠ 0)
    (key : ∀ R : ℕ, ∑ p ∈ (entries N).filter (fun p => R < g p), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => ¬ R < g p), Nat.choose p.1 p.2) :
    ∑ p ∈ (entries N).filter (fun p => 0 < α * (g p : ℝ) + c), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => α * (g p : ℝ) + c < 0), Nat.choose p.1 p.2 := by
  set R := ⌊-c / α⌋₊ with hR
  rcases hα.lt_or_gt with h | h
  · have hneg : ∀ p ∈ entries N, (α * (g p : ℝ) + c < 0 ↔ R < g p) := by
      intro p hp
      rw [← floor_cut _ _ (hg p hp), div_lt_iff_of_neg h]
      constructor <;> intro <;> linarith
    have hpos : ∀ p ∈ entries N, (0 < α * (g p : ℝ) + c ↔ ¬ R < g p) := by
      intro p hp
      rw [← hneg p hp]
      have := hv p hp
      constructor
      · intro h1 h2; linarith
      · intro h1; push Not at h1; exact lt_of_le_of_ne h1 (Ne.symm this)
    rw [Finset.filter_congr hpos, Finset.filter_congr hneg]
    exact (key R).symm
  · have hpos : ∀ p ∈ entries N, (0 < α * (g p : ℝ) + c ↔ R < g p) := by
      intro p hp
      rw [← floor_cut _ _ (hg p hp), div_lt_iff₀ h]
      constructor <;> intro <;> linarith
    have hneg : ∀ p ∈ entries N, (α * (g p : ℝ) + c < 0 ↔ ¬ R < g p) := by
      intro p hp
      rw [← hpos p hp]
      have := hv p hp
      constructor
      · intro h1 h2; linarith
      · intro h1; push Not at h1; exact lt_of_le_of_ne h1 this
    rw [Finset.filter_congr hpos, Finset.filter_congr hneg]
    exact key R

theorem mem_entries {N : ℕ} {p : ℕ × ℕ} :
    p ∈ entries N ↔ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 + 1 ≤ p.1 := by
  simp only [entries, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma sum_entries_rows {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ × ℕ → M) :
    ∑ p ∈ entries N, g p = ∑ r ∈ range (N + 1), ∑ k ∈ Ioo 0 r, g (r, k) := by
  rw [entries, sum_filter, sum_product]
  refine sum_congr rfl fun r hr => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, mem_range, mem_Ioo] at hr ⊢
  omega

lemma sum_entries_cols {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ × ℕ → M) :
    ∑ p ∈ entries N, g p = ∑ k ∈ Ioo 0 N, ∑ r ∈ Ioc k N, g (r, k) := by
  rw [entries, sum_filter, sum_product_right]
  have h1 : ∀ k ∈ range (N + 1), (∑ r ∈ range (N + 1),
      if 1 ≤ (r, k).2 ∧ (r, k).2 + 1 ≤ (r, k).1 then g (r, k) else 0) =
      if k ∈ Ioo 0 N then ∑ r ∈ Ioc k N, g (r, k) else 0 := by
    intro k hk
    rw [← sum_filter]
    split_ifs with hkk
    · refine sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [mem_filter, mem_range, mem_Ioc, mem_Ioo] at hk hkk ⊢
      omega
    · refine sum_eq_zero fun r hr => ?_
      simp only [mem_filter, mem_range, mem_Ioo] at hr hkk hk
      omega
  rw [sum_congr rfl h1, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, mem_range, mem_Ioo]
  omega

lemma row_sum (r : ℕ) : ∑ k ∈ Ioo 0 r, r.choose k = 2 ^ r - 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hset : range (r + 1) = insert 0 (insert r (Ioo 0 r)) := by
    ext k; simp only [mem_range, mem_insert, mem_Ioo]; omega
  have h := Nat.sum_range_choose r
  rw [hset, sum_insert (by simp; omega), sum_insert (by simp)] at h
  simp only [Nat.choose_zero_right, Nat.choose_self] at h
  omega

lemma rows_total_add (R : ℕ) :
    (∑ r ∈ range (R + 1), (2 ^ r - 2)) + 2 * R + 2 = 2 ^ (R + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    have : 2 ≤ 2 ^ (R + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (R + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ 2 (R + 1)]
    omega

lemma total_add (N : ℕ) :
    (∑ p ∈ entries N, p.1.choose p.2) + 2 * N + 2 = 2 ^ (N + 1) := by
  rw [sum_entries_rows, sum_congr rfl fun r _ => row_sum r]; exact rows_total_add N

lemma total_pos {N : ℕ} (hN : 2 ≤ N) : 0 < ∑ p ∈ entries N, p.1.choose p.2 := by
  refine sum_pos' (fun p _ => Nat.zero_le _) ⟨(2, 1), ?_, ?_⟩
  · rw [mem_entries]; simp; omega
  · decide

lemma col_sum_add {N k : ℕ} (hk : k ≤ N) :
    (∑ r ∈ Ioc k N, r.choose k) + 1 = (N + 1).choose (k + 1) := by
  rw [← Nat.sum_Icc_choose N k]
  have hset : Icc k N = insert k (Ioc k N) := by
    ext r; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
  rw [hset, sum_insert (by simp), Nat.choose_self, add_comm]

lemma partial_reflect {n m : ℕ} (hm : m < n) :
    (∑ j ∈ range (m + 1), n.choose j) + ∑ j ∈ range (n - m), n.choose j = 2 ^ n := by
  rw [← Nat.sum_range_choose n]
  have h2 : ∑ j ∈ range (n - m), n.choose j = ∑ j ∈ Ico (m + 1) (n + 1), n.choose j := by
    rw [← sum_range_reflect]
    rw [sum_Ico_eq_sum_range]
    have : n + 1 - (m + 1) = n - m := by omega
    rw [this]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [← Nat.choose_symm (by omega)]
    congr 1
    omega
  rw [h2, sum_range_add_sum_Ico _ (by omega)]

theorem self_le_choose : ∀ n k : ℕ, 1 ≤ k → k + 1 ≤ n → n ≤ n.choose k
  | 0, k, h1, h2 => by omega
  | n + 1, k, h1, h2 => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    rcases Nat.eq_zero_or_pos k' with rfl | hk
    · simp
    · have := self_le_choose n k' hk (by omega)
      have := Nat.choose_pos (show k' + 1 ≤ n by omega)
      omega

theorem choose_big {n m : ℕ} (hm : 2 ≤ m) (hn : m + 2 ≤ n) : 2 * (n - 1) ≤ n.choose m := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.choose_succ_succ', Nat.add_sub_cancel]
  have := self_le_choose n' m' (by omega) (by omega)
  have := self_le_choose n' (m' + 1) (by omega) (by omega)
  omega

/-- The partial row sum `P(m)` of row `n` never equals `2^(n-1) + m` for `2 ≤ m ≤ n-2`. -/
theorem key_P {n m : ℕ} (hm : 2 ≤ m) (hn : m + 2 ≤ n) :
    2 * ∑ j ∈ range (m + 1), n.choose j ≠ 2 ^ n + 2 * m := by
  have hr := partial_reflect (n := n) (m := m) (by omega)
  rcases le_or_gt (m + 1) (n - m) with h | h
  · have := sum_le_sum_of_subset (f := fun j => n.choose j) (range_subset_range.2 h)
    omega
  · have hs := sum_range_add_sum_Ico (fun j => n.choose j) (show n - m ≤ m + 1 by omega)
    have hb : n.choose m ≤ ∑ j ∈ Ico (n - m) (m + 1), n.choose j :=
      single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _)
        (mem_Ico.2 ⟨by omega, by omega⟩)
    have := choose_big hm hn
    omega

lemma cols_split (N : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ p ∈ (entries N).filter (fun p => Q p.2), Nat.choose p.1 p.2 =
      ∑ k ∈ (Ioo 0 N).filter Q, ((N + 1).choose (k + 1) - 1) := by
  rw [sum_filter, sum_entries_cols, sum_filter]
  refine sum_congr rfl fun k hk => ?_
  by_cases h : Q k
  · simp only [h, if_true]
    have := col_sum_add (N := N) (k := k) (by rw [mem_Ioo] at hk; omega)
    omega
  · simp [h]

lemma colsL (N : ℕ) : ∀ R : ℕ, R + 1 ≤ N →
    (∑ k ∈ Ioc 0 R, ((N + 1).choose (k + 1) - 1)) + R + 1 + (N + 1) =
      ∑ j ∈ range (R + 2), (N + 1).choose j := by
  intro R
  induction R with
  | zero => intro _; simp [sum_range_succ]
  | succ R ih =>
    intro hR
    rw [sum_Ioc_succ_top (by omega), sum_range_succ (n := R + 2)]
    have := ih (by omega)
    have := Nat.choose_pos (show R + 1 + 1 ≤ N + 1 by omega)
    have e2 : (N + 1).choose (R + 1 + 1) = (N + 1).choose (R + 2) := rfl
    omega

/-- Vertical cuts (columns). -/
theorem cols_key (N : ℕ) (hN : 2 ≤ N) (R : ℕ) :
    ∑ p ∈ (entries N).filter (fun p => R < p.2), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => ¬ R < p.2), Nat.choose p.1 p.2 := by
  intro heq
  have hsplit := sum_filter_add_sum_filter_not (entries N) (fun p => R < p.2)
    (fun p => Nat.choose p.1 p.2)
  have hT := total_add N
  have hTp := total_pos hN
  by_cases hR0 : R = 0
  · have e : (entries N).filter (fun p => ¬ R < p.2) = ∅ :=
      filter_false_of_mem (fun p hp => by rw [mem_entries] at hp; omega)
    rw [e, sum_empty] at heq hsplit
    omega
  by_cases hRN : N ≤ R + 1
  · have e : (entries N).filter (fun p => R < p.2) = ∅ :=
      filter_false_of_mem (fun p hp => by rw [mem_entries] at hp; omega)
    rw [e, sum_empty] at heq hsplit
    omega
  have hL : ∑ p ∈ (entries N).filter (fun p => ¬ R < p.2), Nat.choose p.1 p.2 =
      ∑ k ∈ Ioc 0 R, ((N + 1).choose (k + 1) - 1) := by
    rw [cols_split N (fun k => ¬ R < k)]
    congr 1
    ext k; simp only [mem_filter, mem_Ioo, mem_Ioc]; omega
  have hP := colsL N R (by omega)
  have hk := key_P (n := N + 1) (m := R + 1) (by omega) (by omega)
  rw [show R + 1 + 1 = R + 2 by omega] at hk
  omega

lemma rows_split (N : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ p ∈ (entries N).filter (fun p => Q p.1), Nat.choose p.1 p.2 =
      ∑ r ∈ (range (N + 1)).filter Q, (2 ^ r - 2) := by
  rw [sum_filter, sum_entries_rows, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : Q r <;> simp [h, row_sum]

theorem rows_key (N : ℕ) (hN : 2 ≤ N) (R : ℕ) :
    ∑ p ∈ (entries N).filter (fun p => R < p.1), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => ¬ R < p.1), Nat.choose p.1 p.2 := by
  rw [rows_split N (fun r => R < r), rows_split N (fun r => ¬ R < r)]
  rcases le_or_gt N R with h | h
  · have e : (range (N + 1)).filter (fun r => R < r) = ∅ :=
      filter_false_of_mem (fun r hr => by rw [mem_range] at hr; omega)
    rw [e, sum_empty]
    have : 2 ^ 2 - 2 ≤ ∑ r ∈ (range (N + 1)).filter (fun r => ¬ R < r), (2 ^ r - 2) :=
      single_le_sum (f := fun r : ℕ => 2 ^ r - 2) (fun _ _ => Nat.zero_le _)
        (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩)
    have h4 : (2 : ℕ) ^ 2 - 2 = 2 := by norm_num
    omega
  · have e : (range (N + 1)).filter (fun r => ¬ R < r) = range (R + 1) := by
      ext r; simp only [mem_filter, mem_range]; omega
    rw [e]
    have hL := rows_total_add R
    have hU1 : 2 ^ (R + 1) - 2 ≤ ∑ r ∈ (range (N + 1)).filter (fun r => R < r), (2 ^ r - 2) :=
      single_le_sum (f := fun r : ℕ => 2 ^ r - 2) (fun _ _ => Nat.zero_le _)
        (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩)
    have hU2 : 2 ^ 2 - 2 ≤ ∑ r ∈ (range (N + 1)).filter (fun r => R < r), (2 ^ r - 2) := by
      by_cases hR : R = 0
      · exact single_le_sum (f := fun r : ℕ => 2 ^ r - 2) (fun _ _ => Nat.zero_le _)
          (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩)
      · exact le_trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 2) hU1
    have h4 : (2 : ℕ) ^ 2 - 2 = 2 := by norm_num
    by_cases hR : R = 0
    · have h0 : ∑ r ∈ range (R + 1), (2 ^ r - 2) = 0 := by subst hR; simp
      omega
    · omega

/-- The reflection `(r, k) ↦ (r, r - k)` turns anti-diagonals into columns. -/
theorem anti_eq (N : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ p ∈ (entries N).filter (fun p => Q (p.1 - p.2)), Nat.choose p.1 p.2 =
      ∑ p ∈ (entries N).filter (fun p => Q p.2), Nat.choose p.1 p.2 := by
  apply Finset.sum_nbij' (fun p => (p.1, p.1 - p.2)) (fun p => (p.1, p.1 - p.2))
  · intro p hp
    simp only [Finset.mem_filter, mem_entries] at hp ⊢
    refine ⟨⟨hp.1.1, by omega, by omega⟩, hp.2⟩
  · intro p hp
    simp only [Finset.mem_filter, mem_entries] at hp ⊢
    refine ⟨⟨hp.1.1, by omega, by omega⟩, ?_⟩
    rw [show p.1 - (p.1 - p.2) = p.2 by omega]; exact hp.2
  · intro p hp
    simp only [Finset.mem_filter, mem_entries] at hp
    ext <;> simp; omega
  · intro p hp
    simp only [Finset.mem_filter, mem_entries] at hp
    ext <;> simp; omega
  · intro p hp
    simp only [Finset.mem_filter, mem_entries] at hp
    exact (Nat.choose_symm (by omega)).symm

theorem anti_key (N : ℕ) (hN : 2 ≤ N) (R : ℕ) :
    ∑ p ∈ (entries N).filter (fun p => R < p.1 - p.2), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => ¬ R < p.1 - p.2), Nat.choose p.1 p.2 := by
  rw [anti_eq N (fun x => R < x), anti_eq N (fun x => ¬ R < x)]
  exact cols_key N hN R

theorem deg_case (N : ℕ) (hN : 2 ≤ N) (c : ℝ) (hv : ∀ p ∈ entries N, side 0 0 c p ≠ 0) :
    ∑ p ∈ (entries N).filter (fun p => 0 < side 0 0 c p), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side 0 0 c p < 0), Nat.choose p.1 p.2 := by
  have h21 : ((2 : ℕ), (1 : ℕ)) ∈ entries N := mem_entries.2 ⟨hN, le_refl _, le_refl _⟩
  have hc : c ≠ 0 := by simpa [side] using hv _ h21
  simp only [side, zero_mul, zero_add]
  rcases hc.lt_or_gt with h | h
  · have e1 : (entries N).filter (fun _ => 0 < c) = ∅ := Finset.filter_false_of_mem (fun _ _ => by linarith)
    rw [e1, Finset.sum_empty]
    have : 2 ≤ ∑ p ∈ (entries N).filter (fun _ => c < 0), Nat.choose p.1 p.2 :=
      Finset.single_le_sum (f := fun p : ℕ × ℕ => Nat.choose p.1 p.2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.2 ⟨h21, h⟩)
    omega
  · have e1 : (entries N).filter (fun _ => c < 0) = ∅ := Finset.filter_false_of_mem (fun _ _ => by linarith)
    rw [e1, Finset.sum_empty]
    have : 2 ≤ ∑ p ∈ (entries N).filter (fun _ => 0 < c), Nat.choose p.1 p.2 :=
      Finset.single_le_sum (f := fun p : ℕ × ℕ => Nat.choose p.1 p.2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.2 ⟨h21, h⟩)
    omega
end OMA.R_mse_4815847_R2
end

-- BEGIN mse-4815847.R2.H1.R1
section

/-!
A simultaneous sign reversal normalizes both coefficients to positive. A separate
argument for the steeper directions only needs binomial sums in the final two rows.
The second subgoal confines the remaining positive directions to `2a < (N - 5)b`.

Source: https://mathoverflow.net/questions/514243
Credit: @studer
-/

namespace OMA.R_mse_4815847_R2_H1_R1

open OMA.S_mse_4815847 Finset

/-- The direction range in which every putative balanced cut reduces to two rows. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ a b c : ℝ, 0 < a → 0 < b → ((N : ℝ) - 5) * b ≤ 2 * a →
    (∀ p ∈ entries N, side a b c p ≠ 0) →
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2

/-- The remaining positive directions. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ a b c : ℝ, 0 < a → 0 < b → 2 * a < ((N : ℝ) - 5) * b →
    (∀ p ∈ entries N, side a b c p ≠ 0) →
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2
end OMA.R_mse_4815847_R2_H1_R1
end
-- STEP mse-4815847.R2.H1.R1.H1
example : OMA.R_mse_4815847_R2_H1_R1.H1 := by
  unfold OMA.R_mse_4815847_R2_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-4815847.R2.H1.R1.H1
-- END mse-4815847.R2.H1.R1

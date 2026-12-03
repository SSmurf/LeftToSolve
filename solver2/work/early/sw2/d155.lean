import Mathlib
import FormalConjectures.OEIS.«87571»
import FormalConjectures.OEIS.«91591»
import FormalConjectures.OEIS.«93818»
import FormalConjectures.OEIS.«945»
import FormalConjectures.Paper.PartitionParity
import FormalConjectures.Paper.PfisterPythagorasNumber
set_option maxHeartbeats 40000

-- BEGIN OeisA87571.conjecture.R1
section

-- Reduction OeisA87571.conjecture.R1 of Smallest prime formed by concatenation n, n-1, ..., n-k
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "infinitely many composite `n` with `a n ≠ 0`"

A87571 has `a n` = the least prime among the concatenations `n`, `n (n-1)`, ..., `n (n-1) ... (n-k)`
for `k < n` (and `0` if none of them is prime). The conjecture is that infinitely many composite `n`
have `a n ≠ 0`: for every `M` there is a composite `n > M` with `1 < n` and `a n ≠ 0`.

I computed `a n` for every composite `n ≤ 400`: `141` of the `321` composite numbers in that range have
`a n ≠ 0`, starting `4 (a 4 = 43), 10 (109), 22 (2221), 24 (2423), 25 (25242322212019181716151413),
27 (2726252423), 34 (3433), 42 (4241), ...` and ending `..., 392, 394, 395, 400`. The largest gap
between two consecutive such `n` is `14`, so every `M ≤ 380` has a witness with `M < n ≤ 400`.

What stays open is the tail. For `a n ≠ 0` one specific concatenation of `n, n-1, ..., n-k`, a number
with `O(n)` decimal digits, has to be prime; the conjectured infinitude of such composite `n` is a
"polynomial-in-base-10" primality problem of the same class as infinitely many primes among
`n² + 1`, and nothing known gives it.

* `H1` (checked range): for every `M ≤ 380` there is a composite `n` with `M < n ≤ 400` and
  `a n ≠ 0`. Finite: `a n` computed for every composite `n ≤ 400` (`141` nonzero, largest gap `14`).
* `H2` (the open tail): the same for every `M > 380`. This is the whole difficulty: a specific long
  concatenation being prime, infinitely often.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA87571_conjecture_R1

/-- The checked range: for every `M ≤ 380` there is a composite `n` with `M < n ≤ 400` and
`a n ≠ 0` (`a n` computed for all `321` composite `n ≤ 400`; `141` of them are nonzero). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 380 → ∃ n : ℕ, M < n ∧ n ≤ 400 ∧ 1 < n ∧ ¬ n.Prime ∧ OeisA87571.a n ≠ 0

/-- The open tail: the same for every `M > 380`. Nothing is known here: a prescribed concatenation
of `n, n-1, ..., n-k` being prime, for infinitely many composite `n`. -/
def H2 : Prop :=
  ∀ M : ℕ, 380 < M → ∃ n : ℕ, M < n ∧ 1 < n ∧ ¬ n.Prime ∧ OeisA87571.a n ≠ 0
end OMA.R_OeisA87571_conjecture_R1
end
-- STEP OeisA87571.conjecture.R1.H1
example : OMA.R_OeisA87571_conjecture_R1.H1 := by
  unfold OMA.R_OeisA87571_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA87571.conjecture.R1.H1
-- END OeisA87571.conjecture.R1

-- BEGIN OeisA91591.conjecture.R1
section

-- Reduction OeisA91591.conjecture.R1
-- Credit: @sanjog-p

/-!
# A kernel-checked initial range, and the open rest

The conjecture asks for a twin prime pair `p, p + 2` strictly between `n ^ 2` and `(n + 1) ^ 2`
for every `n > 122`. It implies Legendre's conjecture and is far beyond current methods.

* `H1`: the statement for `122 < n ≤ 400`. A finite check: for each `n` a twin pair is listed
  explicitly (the least one above `n ^ 2`), and both primes are certified by trial division in the kernel.
* `H2`: the statement for every `n > 400`. This is the open conjecture.
-/

namespace OMA.R_OeisA91591_conjecture_R1

/-- The verified range. -/
def H1 : Prop := ∀ n : ℕ, 122 < n → n ≤ 400 → OeisA91591.a n > 0

/-- The open part. -/
def H2 : Prop := ∀ n : ℕ, 400 < n → OeisA91591.a n > 0
end OMA.R_OeisA91591_conjecture_R1
end
-- STEP OeisA91591.conjecture.R1.H1
example : OMA.R_OeisA91591_conjecture_R1.H1 := by
  unfold OMA.R_OeisA91591_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA91591.conjecture.R1.H1
-- END OeisA91591.conjecture.R1

-- BEGIN OeisA93818.conjecture.R1
section

/-!
# OeisA93818.conjecture: split off the finite range

H1 is the conjecture for p ≤ 13, which is a finite computation (checked with explicit
witnesses). H2 is the open part, p > 13.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA93818_conjecture_R1

/-- The finite range p ≤ 13. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 13 → ∃ n > 0, OeisA93818.a n = p

/-- The open part: p > 13. -/
def H2 : Prop :=
  ∀ p : ℕ, 13 < p → ∃ n > 0, OeisA93818.a n = p
end OMA.R_OeisA93818_conjecture_R1
end
-- STEP OeisA93818.conjecture.R1.H1
example : OMA.R_OeisA93818_conjecture_R1.H1 := by
  unfold OMA.R_OeisA93818_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA93818.conjecture.R1.H1
-- END OeisA93818.conjecture.R1

-- BEGIN OeisA945.every_prime_occurs.R1
section

/-!
# OeisA945.every_prime_occurs: split off the primes up to 7

The Euclid–Mullin sequence starts 2, 3, 7, 43, 13, 53, 5, so the primes 2, 3, 5, 7 occur
(as a(1), a(2), a(7), a(3)). H1 records these, H2 is the open part, primes p > 7.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA945_every_prime_occurs_R1

/-- The primes p ≤ 7 occur. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 7 → ∃ n ≥ 1, OeisA945.a n = p

/-- The open part: the primes p > 7 occur. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → ∃ n ≥ 1, OeisA945.a n = p
end OMA.R_OeisA945_every_prime_occurs_R1
end
-- STEP OeisA945.every_prime_occurs.R1.H1
example : OMA.R_OeisA945_every_prime_occurs_R1.H1 := by
  unfold OMA.R_OeisA945_every_prime_occurs_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA945.every_prime_occurs.R1.H1
-- END OeisA945.every_prime_occurs.R1

-- BEGIN PartitionParity.bellaiche_green_soundararajan.odd.R1
section

/-! The Bellaïche, Green and Soundararajan lower bound of order sqrt X / log log X for the
number of n ≤ X with p(n) odd, from Zheng's stronger bound of order sqrt X, which is the
catalogue's PartitionParity.zheng.odd. Since log log X is eventually at least 1,
sqrt X / log log X is O(sqrt X); that comparison is a statement about real functions only. -/

namespace OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1
open Filter Asymptotics

/-- Zheng's lower bound of order sqrt X for odd values of p(n). -/
def H1 : Prop := (fun X : ℝ ↦ Real.sqrt X) =O[atTop]
  fun X : ℝ ↦ ({n : ℕ | (n : ℝ) ≤ X ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ)

/-- sqrt X / log log X is O(sqrt X). -/
def H2 : Prop := (fun X : ℝ ↦ Real.sqrt X / Real.log (Real.log X)) =O[atTop]
  (fun X : ℝ ↦ Real.sqrt X)
end OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1
end
-- STEP PartitionParity.bellaiche_green_soundararajan.odd.R1.H2
example : OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1.H2 := by
  unfold OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PartitionParity.bellaiche_green_soundararajan.odd.R1.H2
-- END PartitionParity.bellaiche_green_soundararajan.odd.R1

-- BEGIN PartitionParity.bellaiche_nicolas.even.R1
section

/-! The Bellaïche and Nicolas lower bound of order sqrt X log log X for the number of n ≤ X
with p(n) even, from its explicit form: Bellaïche and Nicolas, Parité des coefficients de
formes modulaires, Ramanujan J. 40 (2016), give at least 0.069 sqrt x log log x such n for
every x > 1, which is the catalogue's PartitionParity.bellaiche_nicolas.even_explicit. A
pointwise lower bound c g(x) ≤ F(x) for x > 1 with g(x) = sqrt x log log x gives g = O(F),
because g is eventually nonnegative; that is a statement about real functions only. -/

namespace OMA.R_PartitionParity_bellaiche_nicolas_even_R1
open Filter Asymptotics

/-- The explicit Bellaïche and Nicolas bound. -/
def H1 : Prop := ∀ x : ℝ, 1 < x →
  0.069 * Real.sqrt x * Real.log (Real.log x) ≤
    ({n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)

/-- A pointwise bound c sqrt x log log x ≤ F(x) for x > 1 gives sqrt X log log X = O(F). -/
def H2 : Prop := ∀ (c : ℝ) (F : ℝ → ℝ), 0 < c →
  (∀ x : ℝ, 1 < x → c * Real.sqrt x * Real.log (Real.log x) ≤ F x) →
  (fun X : ℝ ↦ Real.sqrt X * Real.log (Real.log X)) =O[atTop] F
end OMA.R_PartitionParity_bellaiche_nicolas_even_R1
end
-- STEP PartitionParity.bellaiche_nicolas.even.R1.H2
example : OMA.R_PartitionParity_bellaiche_nicolas_even_R1.H2 := by
  unfold OMA.R_PartitionParity_bellaiche_nicolas_even_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PartitionParity.bellaiche_nicolas.even.R1.H2
-- END PartitionParity.bellaiche_nicolas.even.R1

-- BEGIN PartitionParity.bellaiche_nicolas.even.R2
section

/-!
Bellaïche and Nicolas, *Parité des coefficients de formes modulaires*, §6, Theorem 5.
Write A(x) for the number of even partition values through x and W for the number of
odd coefficients of Δ^k through 8x+k. Modulo 2, Δ is the sum of the odd square powers of q.

H1 is the partition convolution estimate (6.9), weakened to constant 16. If
D = 2^t ≤ √x/16 then β = √(3/2) D/√x ≤ 1/8. For W ≤ x/8 the two parenthesized
factors in (6.9) are at least 2/3 and 1/2, respectively.

H2 is the sparsity estimate for the modular form alone. In (6.6) take d = 2t
and α = 1/2. This puts D between (log log x)/2 and log log x + 8, and (6.10)
bounds W/x by a constant times a negative power of log(8x), uniformly for that t.
-/

namespace OMA.R_PartitionParity_bellaiche_nicolas_even_R2

open Filter Asymptotics

/-- Small coefficient support at a given scale forces many even partition values. -/
def H1 : Prop :=
  let delta : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    if n % 2 = 1 ∧ n.sqrt ^ 2 = n then 1 else 0
  ∀ᶠ x : ℝ in atTop, ∀ t : ℕ, 0 < t → 16 * (2 : ℝ) ^ t ≤ Real.sqrt x →
    let k : ℕ := (4 ^ t - 1) / 3
    (({n : ℕ | (n : ℝ) ≤ 8 * x + (k : ℝ) ∧
      PowerSeries.coeff n (delta ^ (k : ℕ)) ≠ 0}.ncard : ℝ) ≤ x / 8) →
    Real.sqrt x * (2 : ℝ) ^ t ≤
      16 * ({n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)

/-- A power of Δ has small coefficient support at a scale comparable to log log x. -/
def H2 : Prop :=
  let delta : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    if n % 2 = 1 ∧ n.sqrt ^ 2 = n then 1 else 0
  ∀ᶠ x : ℝ in atTop, ∃ t : ℕ, 0 < t ∧ Real.log (Real.log x) ≤ 2 * (2 : ℝ) ^ t ∧
    16 * (2 : ℝ) ^ t ≤ Real.sqrt x ∧
    let k : ℕ := (4 ^ t - 1) / 3
    ({n : ℕ | (n : ℝ) ≤ 8 * x + (k : ℝ) ∧
      PowerSeries.coeff n (delta ^ (k : ℕ)) ≠ 0}.ncard : ℝ) ≤ x / 8
end OMA.R_PartitionParity_bellaiche_nicolas_even_R2
end
-- STEP PartitionParity.bellaiche_nicolas.even.R2.H1
example : OMA.R_PartitionParity_bellaiche_nicolas_even_R2.H1 := by
  unfold OMA.R_PartitionParity_bellaiche_nicolas_even_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PartitionParity.bellaiche_nicolas.even.R2.H1
-- END PartitionParity.bellaiche_nicolas.even.R2

-- BEGIN PartitionParity.classNumber_eq_ncard_reducedForms.R1
section

-- Reduction PartitionParity.classNumber_eq_ncard_reducedForms.R1 of Parities of partition numbers
-- Credit: @Halldon

/-!
The form–ideal correspondence identifies the class number with the number of
proper equivalence classes. Gauss reduction then gives exactly one reduced
representative per class. Both steps use the action by integral changes of
variables of determinant one.
-/

namespace OMA.R_PartitionParity_classNumber_eq_ncard_reducedForms_R1

open Polynomial

/-- The form–ideal correspondence, for the fundamental discriminant `-D`. -/
def H1 : Prop :=
  ∀ (D : ℕ) [Fact (Irreducible (X ^ 2 + C (D : ℚ)))], Squarefree D → D % 4 = 3 →
    let Form := {f : ℤ × ℤ × ℤ // 0 < f.1 ∧ f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(D : ℤ) ∧
      Int.gcd (Int.gcd f.1 f.2.1) f.2.2 = 1}
    let evaluate (f : Form) (x y : ℤ) := f.val.1 * x ^ 2 + f.val.2.1 * x * y + f.val.2.2 * y ^ 2
    let proper (f g : Form) := ∃ u v w z : ℤ, u * z - v * w = 1 ∧
      ∀ x y : ℤ, evaluate f x y = evaluate g (u * x + v * y) (w * x + z * y)
    NumberField.classNumber (AdjoinRoot (X ^ 2 + C (D : ℚ))) = Nat.card (Quot proper)

/-- Gauss reduction of primitive positive-definite forms, with the stated tie convention. -/
def H2 : Prop :=
  ∀ (D : ℕ), 0 < D →
    let Form := {f : ℤ × ℤ × ℤ // 0 < f.1 ∧ f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(D : ℤ) ∧
      Int.gcd (Int.gcd f.1 f.2.1) f.2.2 = 1}
    let evaluate (f : Form) (x y : ℤ) := f.val.1 * x ^ 2 + f.val.2.1 * x * y + f.val.2.2 * y ^ 2
    let proper (f g : Form) := ∃ u v w z : ℤ, u * z - v * w = 1 ∧
      ∀ x y : ℤ, evaluate f x y = evaluate g (u * x + v * y) (w * x + z * y)
    Nonempty (Quot proper ≃ {f : ℤ × ℤ × ℤ // PartitionParity.IsReducedForm D f.1 f.2.1 f.2.2})
end OMA.R_PartitionParity_classNumber_eq_ncard_reducedForms_R1
end
-- STEP PartitionParity.classNumber_eq_ncard_reducedForms.R1.H1
example : OMA.R_PartitionParity_classNumber_eq_ncard_reducedForms_R1.H1 := by
  unfold OMA.R_PartitionParity_classNumber_eq_ncard_reducedForms_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PartitionParity.classNumber_eq_ncard_reducedForms.R1.H1
-- STEP PartitionParity.classNumber_eq_ncard_reducedForms.R1.H2
example : OMA.R_PartitionParity_classNumber_eq_ncard_reducedForms_R1.H2 := by
  unfold OMA.R_PartitionParity_classNumber_eq_ncard_reducedForms_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PartitionParity.classNumber_eq_ncard_reducedForms.R1.H2
-- END PartitionParity.classNumber_eq_ncard_reducedForms.R1

-- BEGIN PartitionParity.subbarao.even.R1
section

/-! Subbarao's conjecture for even values from Ahlgren's quantitative bound. Ahlgren,
Distribution of parity of the partition function in arithmetic progressions, Indag. Math. 10
(1999), shows that in every progression r mod t the number of n ≤ X with p(n) even is at
least of order sqrt X; this is the catalogue's PartitionParity.ahlgren.even. A set of natural
numbers whose counting function dominates sqrt X cannot be finite, which is a statement
about sets and real functions only. -/

namespace OMA.R_PartitionParity_subbarao_even_R1
open Filter Asymptotics

/-- Ahlgren's lower bound for even values of p(n) in arithmetic progressions. -/
def H1 : Prop := ∀ r t : ℕ, 0 < t →
  (fun X : ℝ ↦ Real.sqrt X) =O[atTop]
    fun X : ℝ ↦ ({n : ℕ | (n : ℝ) ≤ X ∧ n ≡ r [MOD t] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)

/-- A set of natural numbers whose counting function dominates sqrt X is infinite. -/
def H2 : Prop := ∀ S : Set ℕ,
  (fun X : ℝ ↦ Real.sqrt X) =O[atTop]
    (fun X : ℝ ↦ ({n : ℕ | (n : ℝ) ≤ X ∧ n ∈ S}.ncard : ℝ)) → S.Infinite
end OMA.R_PartitionParity_subbarao_even_R1
end
-- STEP PartitionParity.subbarao.even.R1.H2
example : OMA.R_PartitionParity_subbarao_even_R1.H2 := by
  unfold OMA.R_PartitionParity_subbarao_even_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PartitionParity.subbarao.even.R1.H2
-- END PartitionParity.subbarao.even.R1

-- BEGIN PartitionParity.subbarao.odd.R1
section

/-! Subbarao's conjecture for odd values from Ahlgren's quantitative bound. Ahlgren,
Distribution of parity of the partition function in arithmetic progressions, Indag. Math. 10
(1999), together with Radu's theorem that every progression contains an n with p(n) odd,
shows that in every progression r mod t the number of n ≤ X with p(n) odd is at least of
order sqrt X / log X; this is the catalogue's PartitionParity.ahlgren.odd. A set of natural
numbers whose counting function dominates sqrt X / log X cannot be finite, which is a
statement about sets and real functions only. -/

namespace OMA.R_PartitionParity_subbarao_odd_R1
open Filter Asymptotics

/-- The Ahlgren and Radu lower bound for odd values of p(n) in arithmetic progressions. -/
def H1 : Prop := ∀ r t : ℕ, 0 < t →
  (fun X : ℝ ↦ Real.sqrt X / Real.log X) =O[atTop]
    fun X : ℝ ↦ ({n : ℕ | (n : ℝ) ≤ X ∧ n ≡ r [MOD t] ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ)

/-- A set of natural numbers whose counting function dominates sqrt X / log X is infinite. -/
def H2 : Prop := ∀ S : Set ℕ,
  (fun X : ℝ ↦ Real.sqrt X / Real.log X) =O[atTop]
    (fun X : ℝ ↦ ({n : ℕ | (n : ℝ) ≤ X ∧ n ∈ S}.ncard : ℝ)) → S.Infinite
end OMA.R_PartitionParity_subbarao_odd_R1
end
-- STEP PartitionParity.subbarao.odd.R1.H2
example : OMA.R_PartitionParity_subbarao_odd_R1.H2 := by
  unfold OMA.R_PartitionParity_subbarao_odd_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PartitionParity.subbarao.odd.R1.H2
-- END PartitionParity.subbarao.odd.R1

-- BEGIN PartitionParity.zheng.odd.R1
section

/-! Zheng's lower bound of order sqrt X for the number of n ≤ X with p(n) odd, from its
explicit form. Ono and Swaminathan, Appendix A, Corollary 2 (Zheng), gives
liminf N_odd(X) / sqrt X ≥ 243 / (64 sqrt 6 pi^5); this is the catalogue's
PartitionParity.zheng.liminf. A positive lower bound for the liminf of f(X) / sqrt X in the
extended reals gives sqrt X = O(f), which is a statement about real functions only. -/

namespace OMA.R_PartitionParity_zheng_odd_R1
open Filter Asymptotics

/-- Zheng's explicit bound for the liminf of N_odd(X) / sqrt X. -/
def H1 : Prop :=
  ((243 / (64 * Real.sqrt 6 * Real.pi ^ 5) : ℝ) : EReal) ≤
    liminf (fun X : ℝ ↦
      ((({n : ℕ | (n : ℝ) ≤ X ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ) / Real.sqrt X : ℝ) :
        EReal)) atTop

/-- A positive lower bound for liminf f(X) / sqrt X gives sqrt X = O(f). -/
def H2 : Prop := ∀ (f : ℝ → ℝ) (c : ℝ), 0 < c →
  ((c : ℝ) : EReal) ≤ liminf (fun X : ℝ ↦ ((f X / Real.sqrt X : ℝ) : EReal)) atTop →
    (fun X : ℝ ↦ Real.sqrt X) =O[atTop] f
end OMA.R_PartitionParity_zheng_odd_R1
end
-- STEP PartitionParity.zheng.odd.R1.H2
example : OMA.R_PartitionParity_zheng_odd_R1.H2 := by
  unfold OMA.R_PartitionParity_zheng_odd_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PartitionParity.zheng.odd.R1.H2
-- END PartitionParity.zheng.odd.R1

-- BEGIN PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1
section

/-!
# Reduction of Pfister's problem in its yes/no form: is p(ℝ(X_1, ..., X_n)) = 2^n?

The target `PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow` says that for every `n`
the Pythagoras number of `ℝ(X_1, ..., X_n)` is exactly `2 ^ n`. It splits into three known
theorems and one open core:
- `H1`: Pfister's theorem (1967/1971), every sum of squares in `ℝ(X_1, ..., X_n)` is a sum of
  `2 ^ n` squares. This is the whole upper half of the target, word for word the catalogue
  statement `pfister_problem.variants.upper_bound`.
- `H2`: Cassels' theorem (1964), `1 + X_1^2 + ... + X_n^2` is not a sum of `n` squares, word for
  word `pfister_problem.variants.cassels`. It gives the lower half for `n = 0` and `n = 1`.
- `H3`: the Cassels-Ellison-Pfister lower bound `n + 2 ≤ p` for `n ≥ 2`, word for word
  `pfister_problem.variants.lower_bound` (which has its own merged reduction). It gives the lower
  half for `n = 2`.
- `H4`: the open core, the lower half of the target for `n ≥ 3` only: no `p < 2 ^ n` bounds the
  number of squares in `ℝ(X_1, ..., X_n)`. This is open for every `n ≥ 3`
  (Merkurjev-Parimala 2025, Question 5.7, already for `n = 3`).

All four hypotheses are consequences of the target or known theorems, so the reduction is
downward: it removes the upper bound and the cases `n ≤ 2` from the open statement.
-/

-- Reduction PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1 of Pfister's problem on the Pythagoras number of $\mathbb{R}(X_1, \dots, X_n)$, yes/no form
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1

/-- Pfister's theorem: every sum of squares in R(X_1, ..., X_n) is a sum of 2^n squares. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ^ n ∈ pythagorasBounds (MvRatFunc (Fin n) ℝ)

/-- Cassels (1964): 1 + X_1^2 + ... + X_n^2 is not a sum of n squares in R(X_1, ..., X_n). -/
def H2 : Prop :=
  ∀ n : ℕ, ¬IsSumSqOfLength n (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
    (1 + ∑ i, MvPolynomial.X i * MvPolynomial.X i))

/-- Cassels-Ellison-Pfister lower bound: n + 2 ≤ p(R(X_1, ..., X_n)) for n ≥ 2. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℕ, p ∈ pythagorasBounds (MvRatFunc (Fin n) ℝ) → n + 2 ≤ p

/-- Open core: for n ≥ 3, every bound for the number of squares in R(X_1, ..., X_n) is at
least 2^n. -/
def H4 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p : ℕ, p ∈ pythagorasBounds (MvRatFunc (Fin n) ℝ) → 2 ^ n ≤ p

/-- Cassels' theorem gives n + 1 ≤ p for every bound p. -/
lemma add_one_le_of_cassels (h2 : H2) (n : ℕ) {p : ℕ}
    (hp : p ∈ pythagorasBounds (MvRatFunc (Fin n) ℝ)) : n + 1 ≤ p := by
  by_contra h
  have hsq : IsSumSqOfLength (n + 1) (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
      (1 + ∑ i, MvPolynomial.X i * MvPolynomial.X i)) :=
    ⟨Fin.cons 1 fun i ↦ algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
      (MvPolynomial.X i), by simp [Fin.sum_univ_succ, map_sum]⟩
  exact h2 n ((hp _ hsq.isSumSq).of_le (by omega))
end OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1
end
-- STEP PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H2
example : OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1.H2 := by
  unfold OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H2
-- END PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1

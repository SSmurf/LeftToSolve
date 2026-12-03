import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a091699

/-!
# OEIS A091699 — row sums of the inverse of an integer triangle

Christian G. Bower defined A091699 as the row sums of A091698, the inverse of
the lower triangular matrix A063967. R. J. Mathar proposed the recurrence in 2012.
Rows and columns start at zero.

Sources: https://oeis.org/A091699, https://oeis.org/A091698, https://oeis.org/A063967.
OEIS Foundation, CC BY-SA 4.0. Lean formalization: @rifter0418.
-/

namespace OMA.S_oeis_a091699

/-- Entry (n,k) of A063967, using its binomial formula. -/
def triangle (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), (Nat.choose j (n - j) : ℤ) * (Nat.choose j k : ℤ)

/-- Entry (n,k) of A091698. Since the diagonal of A063967 is one, forward
substitution in the matrix equation A063967 · A091698 = I gives this formula. -/
def inverseEntry (n k : ℕ) : ℤ :=
  (if n = k then 1 else 0) - ∑ i : Fin n, triangle n i.val * inverseEntry i.val k
termination_by n
decreasing_by exact i.isLt

/-- The sum of row n of A091698. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), inverseEntry n k

/-- Mathar's recurrence, starting where all four sequence indices are defined. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      2 * (n : ℤ) * a n + (13 * (n : ℤ) - 16) * a (n - 1) +
        4 * (4 * (n : ℤ) - 7) * a (n - 2) + 5 * ((n : ℤ) - 2) * a (n - 3) = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a091699

-- END oeis-a091699

-- BEGIN oeis-a091713

namespace OMA.S_oeis_a091713

/-- Coefficient of `x^n` in `g(x)^k` for a formal power series `g` with `g(0) = 0`. -/
def powSeq {R : Type*} [CommRing R] (g : ℕ → R) : ℕ → ℕ → R
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ i ∈ Finset.range (n + 1), g i * powSeq g k (n - i)

/-- Coefficient of `x^n` in the formal power series composition `f(g(x))` (when `g(0) = 0`). -/
def comp {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), f k * powSeq g k n

/-- `r`-fold formal composition `f^[r](x)` of a series `f` with `f(0) = 0`. -/
def iterComp {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → ℕ → R
  | 0, n => if n = 1 then 1 else 0
  | r + 1, n => comp f (iterComp f r) n

/-- OEIS A091713: G.f. `A(x)` satisfies `A(x) = x + x * A(A(A(x)))` (with `A(0) = 0`).
Conjecture: all terms `a(n)` (`n ≥ 1`) are odd. -/
theorem main :
    ∀ a : ℕ → ℤ, a 0 = 0 →
      (∀ n : ℕ, a (n + 1) = (if n = 0 then 1 else 0) + iterComp a 3 n) →
      ∀ n : ℕ, 1 ≤ n → Odd (a n) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a091713

-- END oeis-a091713

-- BEGIN oeis-a091915

/-!
# A091915: maximum of even products of partitions of n

Source: https://oeis.org/A091915
Credit: @sntntHb

`a(n)` is the maximum, over all partitions of `n` whose product of parts is even, of that product
(offset 1; `a(1) = 0` since the only partition of `1` has product `1`, so there is no even
product). The data begins `0, 2, 2, 4, 6, 8, 12, 18, 24, 36, 54, 72, ...`; e.g. the partitions
of `5` have products `5, 4, 6, 3, 4, 2, 1` and the maximal even product is `6`.

The entry records the conjecture (Ralf Stephan, Dec 02 2004):
for `n > 6`, `a(n+3) = 3 * a(n)`.

Here `a n` is the supremum of the even products of the partitions of `n` (a finite set of
naturals), which is `0` when there is none, matching `a(1) = 0`. `main` states the conjecture over
the range `n > 6` given in the entry.
-/

namespace OMA.S_oeis_a091915

/-- `a n`: the maximal even product of the parts of a partition of `n` (OEIS A091915). -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => Even p.parts.prod)).sup
    (fun p => p.parts.prod)

/-- Conjecture of OEIS A091915: `a(n+3) = 3 a(n)` for `n > 6`. -/
theorem main : ∀ n : ℕ, 6 < n → a (n + 3) = 3 * a n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a091915

-- END oeis-a091915

-- BEGIN oeis-a092028

namespace OMA.S_oeis_a092028

/-- `a(n)` (OEIS A092028): the smallest integer `m > 1` such that `m ∣ n ^ m - 1`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 < m ∧ m ∣ n ^ m - 1}

/-- Conjectures 1 and 2 (OEIS A092028): for every `n ≥ 3`, `a(n)` is prime and equals
the least prime factor of `n - 1` (A020639(n - 1)). -/
theorem main : ∀ n : ℕ, 3 ≤ n → (a n).Prime ∧ a n = (n - 1).minFac := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092028

-- END oeis-a092028

-- BEGIN oeis-a092035

/-!
# A092035: Decimal expansion of (Pi/e)^2.

Source: https://oeis.org/A092035
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture: Equals 12*Sum_{k >= 1} ((-1)^(k+1)/k^2) * cos(sqrt(2*k^2*Pi^2/3 - 4)). Cf. A100074.
-/

namespace OMA.S_oeis_a092035

theorem main :
    (Real.pi / Real.exp 1) ^ 2 =
      12 * ∑' k : ℕ,
        ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) *
          Real.cos (Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 3 - 4)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092035

-- END oeis-a092035

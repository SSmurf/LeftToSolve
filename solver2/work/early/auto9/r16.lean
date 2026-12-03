import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a097332

/-!
# The recurrence for the coefficients of OEIS A097332

Source: https://oeis.org/A097332 (Paul Barry).
R. J. Mathar conjectured the recurrence on 26 November 2012.

The polynomial under the square root factors as (1 + X)(1 - 3X).
The binomial series for the two square roots both have constant coefficient one.
-/

namespace OMA.S_oeis_a097332

open PowerSeries

/-- The constant-one square root of `1 - 2X - 3X²`. -/
noncomputable def rootSeries : PowerSeries ℚ :=
  PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) *
    rescale (-3 : ℚ) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))

/-- The generating function `(1-X)⁻¹ (1 + 2X/(1-X+sqrt(1-2X-3X²)))`. -/
noncomputable def generatingSeries : PowerSeries ℚ :=
  (1 - X)⁻¹ * (1 + 2 * X * (1 - X + rootSeries)⁻¹)

noncomputable def a (n : ℕ) : ℚ := coeff n generatingSeries

theorem main : ∀ k : ℕ, let n : ℚ := (k : ℚ) + 3
    (n + 1) * a (k + 3) - 3 * n * a (k + 2) +
    (-n + 5) * a (k + 1) + 3 * (n - 2) * a k = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097332

-- END oeis-a097332

-- BEGIN oeis-a097399

/-!
# A097399: maximum determinant of nine consecutive integers

Source: https://oeis.org/A097399
Credit: @arcstone09

The entries are integers, including when n < 4. Every permutation of the nine
offsets is used. The generating function is stated after multiplication by its
denominator, whose constant coefficient is 1. This retains every coefficient.
-/

namespace OMA.S_oeis_a097399

def offsets : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]

def arrangements : Finset (List ℤ) := offsets.permutations.toFinset


def matrix (n : ℕ) (l : List ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => (n : ℤ) + l.getD (3 * i.val + j.val) 0

def a (n : ℕ) : ℤ := arrangements.sup' (by
    refine ⟨offsets, ?_⟩
    simp only [arrangements, List.mem_toFinset, List.mem_permutations]
    exact List.Perm.refl _) (fun l => (matrix n l).det)

theorem main :
    PowerSeries.mk a * (1 - PowerSeries.X) ^ 2 =
      PowerSeries.X ^ 13 + 12 * PowerSeries.X ^ 3 +
        50 * PowerSeries.X ^ 2 - 68 * PowerSeries.X + (86 : PowerSeries ℤ) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097399

-- END oeis-a097399

-- BEGIN oeis-a097509

/-!
# A Beatty frequency and the self-indexed word A082844

A097509 counts k ≥ 0 for which floor(k√2)−k equals the index.
For such a k one has k < (n+1)/(√2−1) < 3(n+1), giving a finite range.
A082844 starts with 3,2. At the position given by the first i terms'
sum it copies term i. Between two successive such positions the symbols
alternate between 2 and 3. The positive symbols and the initial terms
make this a deterministic rule: the first marked position is 3 and each
later one refers to an earlier term. The index shift in Irwin's conjecture
compares its term i with the frequency at i+1.

Bhargava, Kedlaya and Ng described the connection with Putnam 2020 B6.
Sources: https://oeis.org/A097509 and https://oeis.org/A082844
Formalization: @KoaOkano
-/

namespace OMA.S_oeis_a097509

noncomputable def frequency (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (3*(n+1))).filter
    (fun k : ℕ => ⌊(k : ℝ)*Real.sqrt 2⌋ - (k : ℤ) = (n : ℤ))).card

def sumFirst (s : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, s (j+1)

structure FollowsRule (s : ℕ → ℕ) : Prop where
  first : s 1 = 3
  second : s 2 = 2
  alphabet : ∀ n, 1 ≤ n → s n = 2 ∨ s n = 3
  marked : ∀ n, 1 ≤ n → s (sumFirst s n) = s n
  gaps : ∀ n j, 1 ≤ n → 0 < j → j < s (n+1) →
    s (sumFirst s n+j) = 5-s (sumFirst s n+j-1)

theorem main : FollowsRule (fun n => frequency (n+1)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097509

-- END oeis-a097509

-- BEGIN oeis-a097602

/-!
# A097602: a(n+1) = a(n) + number of squares so far; a(1) = 1.

Source: https://oeis.org/A097602
Credit: @rorcores

The entry (offset 1, data 1, 2, 3, 4, 6, 8, 10, 12, 14, 16, 19, 22, 25, 29, 33, 37, 41, 45, 49, ...)
records in its COMMENTS section:

  Conjecture: a(n) = m^2 iff m mod 3 > 0.

Conventions:
* The sequence is indexed from `1`: `a(1) = 1` and, for `n ≥ 1`,
  `a(n+1) = a(n) + (number of squares among a(1), ..., a(n))`, as in the entry's examples
  (`a(5) = a(4) + #{1,4} = 4 + 2 = 6`) and in its formula
  `a(n+1) = a(n) + Sum_{k=1..n} A010052(a(k))`. These two conditions determine `a(n)` for all
  `n ≥ 1`; the statement quantifies over every function `a : ℕ → ℕ` satisfying them (the value
  `a 0` plays no role).
* The conjecture says that the squares occurring in the sequence are exactly the squares `m^2`
  with `m` not divisible by `3`: for every `m`, some term `a(n)` (with `n ≥ 1`) equals `m^2` if and
  only if `m mod 3 > 0`.
-/

namespace OMA.S_oeis_a097602

/-- `a` (indexed from `1`) is the sequence A097602: `a(1) = 1` and
`a(n+1) = a(n) + (number of squares among a(1), ..., a(n))` for `n ≥ 1`. -/
def IsA097602 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n →
    a (n + 1) = a n + ((Finset.Icc 1 n).filter fun i => IsSquare (a i)).card

/-- The conjecture of A097602: `m^2` occurs in the sequence if and only if `m mod 3 > 0`. -/
theorem main : ∀ a : ℕ → ℕ, IsA097602 a →
    ∀ m : ℕ, (∃ n : ℕ, 1 ≤ n ∧ a n = m ^ 2) ↔ 0 < m % 3 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097602

-- END oeis-a097602

-- BEGIN oeis-a097933

/-!
# OEIS A097933: an Euler-type product over primes with 3 a quadratic residue

Source: https://oeis.org/A097933
`a n` lists the primes `p` that divide `3^((p-1)/2) - 1` (11, 13, 23, 37, …). Conjecture
(Valianatos, 2021): with `r(n) = (a(n) - 1)/(a(n) + 1)` if `a(n) ≡ 1 (mod 4)` and
`r(n) = (a(n) + 1)/(a(n) - 1)` otherwise, `∏_{n ≥ 1} r(n) = 2/√3`.

Conventions. The product is the limit of its partial products in the natural order of the
primes. `a` is indexed from `1`; `p` ranges over primes with `p ∣ 3^((p-1)/2) - 1` (this
excludes `2` and `3`).

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a097933

open Filter Topology Real

/-- `p` is a prime dividing `3^((p-1)/2) - 1`. -/
def P (p : ℕ) : Prop := p.Prime ∧ p ∣ 3 ^ ((p - 1) / 2) - 1

/-- The factor `r` attached to `p`. -/
noncomputable def r (p : ℕ) : ℝ :=
  if p % 4 = 1 then ((p : ℝ) - 1) / (p + 1) else ((p : ℝ) + 1) / (p - 1)

theorem main :
    Tendsto (fun N : ℕ => ∏ i ∈ Finset.range N, r (Nat.nth P i)) atTop (𝓝 (2 / √3)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097933

-- END oeis-a097933

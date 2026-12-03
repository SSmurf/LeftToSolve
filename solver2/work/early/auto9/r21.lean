import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a218980

/-!
# OEIS A218980: Integers not in A218852.

Source: https://oeis.org/A218980
Credit: @unserus

OEIS: "Conjecture: This sequence is infinite."
A218852 lists the `n` for which `σ(n) = σ(x) + σ(y) + σ(z)` for some positive `x, y, z` with
`n = x + y + z` (`σ` = sum of divisors). A218980 lists the positive integers not in A218852
(`1, 2, 3, 4, 6, 8, 9, ...`).
-/

namespace OMA.S_oeis_a218980

/-- The sum of divisors `σ(n)`. -/
abbrev sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

/-- `n` is in A218852: `σ(n) = σ(x) + σ(y) + σ(z)` with `n = x + y + z`, `x, y, z ≥ 1`. -/
def InA218852 (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = x + y + z ∧ sigma n = sigma x + sigma y + sigma z

/-- The terms of A218980: positive integers not in A218852. -/
def a218980Set : Set ℕ := {n : ℕ | 0 < n ∧ ¬ InA218852 n}

/-- A218980 is infinite. -/
theorem main : a218980Set.Infinite := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a218980

-- END oeis-a218980

-- BEGIN oeis-a219033

/-!
# A219033: Numbers k such that k = x + y, sigma_1(k) = sigma_1(x) + sigma_1(y) and sigma_2(k) = sigma_2(x) + sigma_2(y).

Source: https://oeis.org/A219033
Credit: @chmillera-hub

The entry records the conjecture that this sequence is infinite.

Here `sigma_1` is the sum of the divisors and `sigma_2` is the sum of the squares of the
divisors, which are `ArithmeticFunction.sigma 1` and `ArithmeticFunction.sigma 2` in Mathlib.
The parts `x` and `y` are positive. The first term is `434 = 428 + 6`, where
`sigma_1(434) = 768 = 756 + 12` and `sigma_2(434) = 240500 = 240450 + 50`.
-/

namespace OMA.S_oeis_a219033

/-- There are infinitely many `k` that can be written as `k = x + y` with `x` and `y` positive
such that both the divisor sum and the sum of squares of divisors are additive on this
decomposition. -/
theorem main : {k : ℕ | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ k = x + y ∧
    ArithmeticFunction.sigma 1 k = ArithmeticFunction.sigma 1 x + ArithmeticFunction.sigma 1 y ∧
    ArithmeticFunction.sigma 2 k =
      ArithmeticFunction.sigma 2 x + ArithmeticFunction.sigma 2 y}.Infinite := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a219033

-- END oeis-a219033

-- BEGIN oeis-a219196

/-!
# A219196: a subsequence of the denominators of the Bernoulli numbers

Source: https://oeis.org/A219196 (conjecture in the entry's comments, 2012)

`a(n) = A027642(A131577(n))` (offset 0), where A131577 is zero followed by the powers of 2,
i.e. `A131577(0) = 0` and `A131577(n) = 2^(n-1)` for `n >= 1`, and A027642(m) is the
denominator of the Bernoulli number B_m. Mathlib's `bernoulli` uses B_1 = -1/2; the sign
convention for B_1 does not affect any denominator.

The conjecture: a(15) = a(16) = 131070, and a(17) through a(32) are all 8589934590.
-/

namespace OMA.S_oeis_a219196

/-- A131577: zero followed by the powers of 2. -/
def A131577 (n : ℕ) : ℕ := if n = 0 then 0 else 2 ^ (n - 1)

/-- A027642: denominator of the Bernoulli number `B_n`. -/
noncomputable def A027642 (n : ℕ) : ℕ := (bernoulli n).den

/-- The sequence A219196. -/
noncomputable def a (n : ℕ) : ℕ := A027642 (A131577 n)

theorem main : a 15 = 131070 ∧ a 16 = 131070 ∧
    ∀ n : ℕ, 17 ≤ n → n ≤ 32 → a n = 8589934590 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a219196

-- END oeis-a219196

-- BEGIN oeis-a219211

/-!
# Neighbourhood minima of sorted two-column ternary arrays

Hardin counts distinct output arrays. The input rows, read left to right,
are in lexicographically nondecreasing order from top to bottom. The input
columns, read top to bottom, are in lexicographically nondecreasing order
from left to right. The minimum uses all horizontal, vertical and diagonal neighbours, including the cell itself.
Only cells of the original rectangular board enter the minimum.

The displayed coefficient identity is Barker's ordinary generating function
multiplied by (1-x)^5. Its constant coefficient vanishes because the offset is one.

Source: https://oeis.org/A219211
Formalization: @KoaOkano
-/

namespace OMA.S_oeis_a219211

abbrev Matrix (n : ℕ) := Fin n → Fin 2 → Fin 3

def lexLE {n b : ℕ} (x y : Fin n → Fin b) : Prop :=
  x = y ∨ ∃ k, x k < y k ∧ ∀ j, j < k → x j = y j

def sorted {n : ℕ} (m : Matrix n) : Prop :=
  (∀ i k, i < k → lexLE (m i) (m k)) ∧
  (∀ j l, j < l → lexLE (fun i => m i j) (fun i => m i l))

noncomputable def output {n : ℕ} (m : Matrix n) (i : Fin n) (j : Fin 2) : ℕ :=
  sInf {v : ℕ | ∃ (r : Fin n) (c : Fin 2),
    (Nat.dist r.val i.val ≤ 1 ∧ Nat.dist c.val j.val ≤ 1) ∧ v = (m r c).val}

noncomputable def a (n : ℕ) : ℤ := by
  classical
  exact Int.ofNat ((Finset.univ.filter (@sorted n)).image (@output n)).card

noncomputable def lag (n d : ℕ) : ℤ := if d < n then a (n-d) else 0

def numerator (n : ℕ) : ℤ :=
  ([0, 3, -12, 22, -23, 16, -8, 4, -1] : List ℤ).getD n 0

theorem main :
    (∀ n : ℕ, lag n 0 - 5*lag n 1 + 10*lag n 2 - 10*lag n 3 +
      5*lag n 4 - lag n 5 = numerator n) ∧
    (∀ n : ℕ, 6 < n → a n =
      5*a (n-1) - 10*a (n-2) + 10*a (n-3) - 5*a (n-4) + a (n-5)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a219211

-- END oeis-a219211

-- BEGIN oeis-a219276

/-!
# A219276: Numbers n such that T_4(n) is prime, where T_4(x) = 8x^4 - 8x^2 + 1 is the fourth Chebyshev polynomial (of the first kind).

Source: https://oeis.org/A219276
Credit: @sobrien032

Definition (Michel Lagneau, 2012; OEIS offset 1,1): list the positive natural numbers
`n` for which `T_4(n) = 8n^4 - 8n^2 + 1` is prime, in increasing order. The first
term has index 1 and value 2. The second offset field records that this first
term is already greater than 1 in absolute value. Infinitude means that the set of qualifying
inputs is infinite. The polynomial is evaluated over the integers, and a value
counts as prime when its conversion to a natural number by `Int.toNat` is prime.
Negative values convert to 0 and hence do not count.

The conjecture (Charles R. Greathouse IV, May 29, 2013):
"Sequence is infinite under Bunyakovsky's conjecture."

The entry gives no other conjecture.

Bunyakovsky's conjecture is the general assertion for integer polynomials of
positive degree and positive leading coefficient that are irreducible over
the rationals. If each integer `d > 1` fails to divide the value at some
positive natural input, then the polynomial takes prime values at infinitely
many positive natural inputs.
-/

namespace OMA.S_oeis_a219276

open Polynomial

/-- The fourth Chebyshev polynomial of the first kind over the integers. -/
noncomputable def t4 : ℤ[X] := Chebyshev.T ℤ 4

/-- The inputs that the sequence lists in increasing order. -/
def primeIndices : Set ℕ := {n | 0 < n ∧ (t4.eval (n : ℤ)).toNat.Prime}

/-- Bunyakovsky's conjecture for integer polynomials. -/
def Bunyakovsky : Prop :=
  ∀ f : ℤ[X], 0 < f.natDegree → 0 < f.leadingCoeff →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    (∀ d : ℤ, 1 < d → ∃ n : ℕ, 0 < n ∧ ¬ d ∣ f.eval (n : ℤ)) →
    Set.Infinite {n : ℕ | 0 < n ∧ (f.eval (n : ℤ)).toNat.Prime}

/-- Bunyakovsky's conjecture implies infinitude of A219276. -/
theorem main : Bunyakovsky → primeIndices.Infinite := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a219276

-- END oeis-a219276

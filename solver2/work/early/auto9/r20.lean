import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a218263

/-!
# A218263: Mathar's recurrence

Source: https://oeis.org/A218263
Credit: @ivillar

Status: recorded in the entry as a conjecture; no proof or verification is noted there.

A218263 (offset 3): number of standard Young tableaux of n cells and height >= 3;
data 1, 4, 16, 56, 197, 694, 2494, 9244, 35234, 139228, 566788, 2387048, ...

Conjecture (R. J. Mathar, Jan 04 2017):
(n-6)*(n-3)*(n+1)*a(n) +(-n^3+6*n^2+11*n-36)*a(n-1) -(n-1)*(n^3-4*n^2-21*n+76)*a(n-2)
+2*(n-1)*(n-2)*(3*n-19)*a(n-3) +4*(n-5)*(n-1)*(n-2)*(n-3)*a(n-4) = 0.

Formalization: the entry gives the formula a(n) = A000085(n) - A001405(n), and this formula is used as
the definition here. A001405(n) = binomial(n, floor(n/2)) (its definition; `n / 2` is the floor
division of natural numbers), and A000085 (the number of involutions of n elements) is given in its
entry by a(0) = a(1) = 1, a(n) = a(n-1) + (n-1)*a(n-2) for n > 1. `main` is stated for every
I : ℕ → ℚ with I(0) = I(1) = 1 and this recurrence (these conditions determine I = A000085), for
a(n) = I(n) - binomial(n, floor(n/2)); this gives a(0) = a(1) = a(2) = 0 and a(3) = 1. The sequence has
offset 3 and the recurrence involves a(n-4), so every index is at least the offset for n ≥ 7. `main`
is stated for n ≥ 4, with a(0) = a(1) = a(2) = 0 as given by the formula; this includes every n ≥ 7.
It is checked by the data, for example at n = 7:
(32)*(197) + (-8)*(56) + (-456)*(16) + (120)*(4) + (960)*(1) = 0.
-/

namespace OMA.S_oeis_a218263

/-- Mathar's conjectured recurrence for A218263, a(n) = A000085(n) - A001405(n), for n ≥ 4. -/
theorem main : ∀ I : ℕ → ℚ, I 0 = 1 →
    I 1 = 1 →
    (∀ n : ℕ, 2 ≤ n → I n = I (n - 1) + ((n : ℚ) - 1) * I (n - 2)) →
    ∀ a : ℕ → ℚ, (∀ n : ℕ, a n = I n - (n.choose (n / 2) : ℚ)) →
    ∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) - 6) * ((n : ℚ) - 3) * ((n : ℚ) + 1) * a n +
        (-(n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 + 11 * (n : ℚ) - 36) * a (n - 1) -
        ((n : ℚ) - 1) * ((n : ℚ) ^ 3 - 4 * (n : ℚ) ^ 2 - 21 * (n : ℚ) + 76) * a (n - 2) +
        2 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * (3 * (n : ℚ) - 19) * a (n - 3) +
        4 * ((n : ℚ) - 5) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * a (n - 4) = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a218263

-- END oeis-a218263

-- BEGIN oeis-a218616

/-!
# A218616: The infinite trunk of beanstalk (A179016) with reversed subsections.

Source: https://oeis.org/A218616
Credit: @sobrien032

"This contains the terms in the infinite trunk of beanstalk (A179016) listed in partially
reversed manner: after the initial zero each subsequence lists A213709(n) successive terms
from A179016, descending from (2^n)-1 downwards, usually down to 2^(n-1) (conjectured to
indeed be a power of 2 in each case, apart from 2 itself missing from the beginning of the
sequence)."

A218616 has offset 0,3. We use its irregular-table description, with row 0 equal to [0]
and entries within each row numbered from 0. Reading rows in order gives the
flattened sequence. The positive row with top 2^(m+1)-1 descends
by subtracting the number of binary 1-bits at each step. It stops just before 2^m-1,
which has already been listed. The entry's examples specify A213709(n-1) entries for
row n. The quoted comment's n in A213709(n) is the zero-based block index m = n-1.
A213709 starts at index 0. Its value at m is the number of steps from 2^(m+1)-1 to
2^m-1, given by the difference of the two A071542 counts of steps to reach zero.

A179016 has offset 0,3 and follows the unique strictly increasing infinite path
up from 0 in the predecessor map. We use its OEIS description by descent from
Mersenne numbers: the term at index i is obtained by going down from 2^i-1 until
the number of remaining steps to 0 is i. The consecutive trunk block for row m+1
has indices from one past the depth of 2^m-1 through the depth of 2^(m+1)-1.
The positive rows list these blocks in descending order. Their last terms are 2^m,
except that row 2 is [3], and 2 is absent from the trunk and hence from the table.
-/

namespace OMA.S_oeis_a218616

/-- A000120: the number of ones among the binary digits. -/
def ones (x : ℕ) : ℕ := (Nat.digits 2 x).sum

/-- A011371: the predecessor in the binary beanstalk. -/
def step (x : ℕ) : ℕ := x - ones x

/-- A071542: the number of predecessor steps to zero. -/
def depth (x : ℕ) : ℕ :=
  if x = 0 then 0 else depth (step x) + 1
termination_by x
decreasing_by
  rename_i hx
  have zeroValue (l : List ℕ) (h : l.sum = 0) : Nat.ofDigits 2 l = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.sum_cons] at h
      rw [Nat.ofDigits_cons, show a = 0 by omega, ih (by omega)]
  have hs : 0 < ones x := by
    unfold ones
    by_contra! h
    exact hx ((Nat.ofDigits_digits 2 x).symm.trans
      (zeroValue _ (Nat.eq_zero_of_le_zero h)))
  unfold step
  omega

/-- The Mersenne number at the top of row n, including 0 at n = 0. -/
def top (n : ℕ) : ℕ := 2 ^ n - 1

/-- A213709, indexed from 0. -/
def a213709 (m : ℕ) : ℕ := depth (top (m + 1)) - depth (top m)

/-- A179016, indexed from 0, by descent from a Mersenne number of sufficient depth. -/
def a179016 (i : ℕ) : ℕ := (step^[depth (top i) - i]) (top i)

/-- A218616 as its irregular table, with each row in its listed order. -/
def row : ℕ → List ℕ
  | 0 => [0]
  | m + 1 => List.ofFn (fun j : Fin (a213709 m) => (step^[j.val]) (top (m + 1)))

theorem main :
    row 0 = [0] ∧
    (∀ m : ℕ,
      row (m + 1) =
        List.ofFn (fun j : Fin (a213709 m) => a179016 (depth (top (m + 1)) - j.val)) ∧
      (row (m + 1)).getLast? = some (if m = 1 then 3 else 2 ^ m)) ∧
    (∀ i : ℕ, (∃ n : ℕ, a179016 i ∈ row n) ∧ a179016 i ≠ 2) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a218616

-- END oeis-a218616

-- BEGIN oeis-a218622

/-!
# A218622: A183161 modulo 4 never takes the value 3

Source: https://oeis.org/A218622
Credit: @ivillar

Status: open conjecture (Paul D. Hanna, Nov 03 2012), as listed in the entry.

A218622 (offset 0): a(n) = A183161(n) (mod 4), n >= 0; data 1, 1, 1, 2, 1, 1, 2, 2, 1, 1, 1, 0, ...

A183161 (offset 0) is defined by the convolution
Sum_{k=0..n} A183161(n-k)*A183161(k) = Sum_{k=0..n} C(n+k,n-k)*C(2*n-k,k) = A183160(n),
with A183161(0) = 1; data 1, 1, 5, 26, 145, 841, 5006, ...

Conjecture (Paul D. Hanna, Nov 03 2012): a(n) never equals 3.

Formalization: `A183160 n` is the sum above. The convolution identity determines A183161(0) only up
to sign and then every later term from the earlier ones (2*A183161(0)*A183161(n) = A183160(n) - ...),
so `main` quantifies over every integer sequence A with A(0) = 1 and the convolution identity for
all n ≥ 0 (the listed data show that one exists). `a A n` is A(n) mod 4, a residue in 0..3, and
`main` states a(n) ≠ 3 for every n ≥ 0.
-/

namespace OMA.S_oeis_a218622

/-- A183160(n) = Sum_{k=0..n} C(n+k, n-k) C(2n-k, k). -/
def A183160 (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.choose (n + k) (n - k) * Nat.choose (2 * n - k) k

/-- A218622(n) = A183161(n) mod 4, for a sequence A standing for A183161. -/
def a (A : ℕ → ℤ) (n : ℕ) : ℤ := A n % 4

/-- Hanna's conjecture: A183161(n) mod 4 never equals 3. -/
theorem main : ∀ A : ℕ → ℤ, A 0 = 1 →
    (∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), A (n - k) * A k = (A183160 n : ℤ)) →
    ∀ n : ℕ, a A n ≠ 3 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a218622

-- END oeis-a218622

-- BEGIN oeis-a218755

/-!
# A218755: Denominators of Bernoulli numbers which are == 6 (mod 9).

Source: https://oeis.org/A218755
Credit: @ShoQo

Conjecture: "all first differences 36, 288, 180, 180,... of the sequence are multiples of 36."
(Charles R Greathouse IV, Nov 22 2012: "The conjecture is true, since elements of A090801 are
2 mod 4.")

Formalization notes:
* The terms are the denominators `(bernoulli n).den` (A027642, A090801 is its set of distinct
  values) that are ≡ 6 (mod 9), listed in increasing order (data: 6, 42, 330, 510, ...).
* Consecutive terms of that list are in particular two such denominators, so the statement
  below, that any two denominators ≡ 6 (mod 9) differ by a multiple of 36, implies the
  conjecture for every first difference whatever the ordering of the list.
* Mathlib's `bernoulli` has B(1) = -1/2; the sign convention does not affect denominators.
-/

namespace OMA.S_oeis_a218755

theorem main : ∀ i j : ℕ, (bernoulli i).den % 9 = 6 → (bernoulli j).den % 9 = 6 →
    (36 : ℤ) ∣ ((bernoulli j).den : ℤ) - (bernoulli i).den := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a218755

-- END oeis-a218755

-- BEGIN oeis-a218832

/-!
# A218832: Number of positive integer solutions to the Diophantine equation x + y + 2z = n^2.

Source: https://oeis.org/A218832
Credit: @rickmanelius

Conjectures from Colin Barker, Apr 01 2013: a(n) = (7 + (-1)^n - 8*n^2 + 2*n^4)/8.
G.f.: -x^2*(x^4 - 4*x^3 + 6*x^2 + 8*x + 1) / ((x-1)^5*(x+1)).

Formalization notes:
* Offset 1. `a n` is the number of triples (x, y, z) of positive integers (natural numbers
  x, y, z > 0) with x + y + 2z = n^2: the `Set.ncard` of the solution set. That set is finite
  (each coordinate is at most n^2), so the count is the true number of solutions. The data
  begin 0, 1, 12, 49, 132, 289, 552, 961, ..., matching the entry (a(3) = 12, as in its
  example).
* The closed form is stated in ℚ, so the division by 8 is exact division. It is stated for
  every n ≥ 1, the indices of the sequence (at the unused index 0 the right side is 1, while
  the equation x + y + 2z = 0 has no positive solutions).
* The g.f. is the series of a(n) x^n over n ≥ 1, stated in `PowerSeries ℤ` with the
  denominator multiplied out: (x-1)^5 (x+1) A(x) = -x^2 (x^4 - 4x^3 + 6x^2 + 8x + 1). The
  denominator has constant term -1, a unit, so the two forms say the same thing. The series
  is `PowerSeries.mk` of the values `a n`; its coefficient at x^0 is the count for n = 0,
  which is 0 (no positive solutions of x + y + 2z = 0), so it is exactly the sum over n ≥ 1.
* The formula a(n) = floor(n^4/4-n^2+1) of the entry is not marked as a conjecture and is
  not stated.
-/

namespace OMA.S_oeis_a218832

/-- A218832: a(n) = the number of positive integer solutions (x, y, z) of x + y + 2z = n^2. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {p : ℕ × ℕ × ℕ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + 2 * p.2.2 = n ^ 2}

/-- Barker's conjectures: the closed form for n ≥ 1, and the g.f. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (a n : ℚ) = (7 + (-1) ^ n - 8 * (n : ℚ) ^ 2 + 2 * (n : ℚ) ^ 4) / 8) ∧
    ((PowerSeries.X - 1) ^ 5 * (PowerSeries.X + 1) : PowerSeries ℤ) *
        PowerSeries.mk (fun n => (a n : ℤ)) =
      -PowerSeries.X ^ 2 * (PowerSeries.X ^ 4 - 4 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 +
        8 * PowerSeries.X + 1) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a218832

-- END oeis-a218832

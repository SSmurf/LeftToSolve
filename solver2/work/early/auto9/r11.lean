import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a096069

/-!
# Nonzero terms of OEIS A096069

Source: https://oeis.org/A096069, Amarnath Murthy (2004).
Credit: @MMexicann

A term is zero exactly when no qualifying prime exists. The two known zero
terms correspond to the first and third primes, 2 and 5. The conjecture says
that every other prime occurs as a decimal suffix of a prime that is 1 modulo
the suffix. Congruence modulo ten to the number of digits expresses that suffix.
-/

namespace OMA.S_oeis_a096069

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
    ∃ q : ℕ, q.Prime ∧ q ≡ p [MOD 10 ^ (Nat.digits 10 p).length] ∧ q ≡ 1 [MOD p] := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096069

-- END oeis-a096069

-- BEGIN oeis-a096091

/-!
# A096091: Numbers n with property that largest number formed from digits of n (A004186(n)) is divisible by smallest number formed from digits of n (A004185(n)).

Source: https://oeis.org/A096091

Comments in the entry (Amarnath Murthy, Jun 22 2004):

  The number N = d*10^m*(10^k-1)/9 is a member for all m, k where 1 < d < 10, since the quotient
  is 10^m. E.g., for d = 7, m = 4, k = 8 we get N = 777777770000.
  Conjecture: There are infinitely many terms besides these.

Translation notes (please check):
* A004186(n) = arrange the decimal digits of n in decreasing order; A004185(n) = arrange the
  decimal digits of n in increasing order, then omit the (leading) zeros.
  `Nat.digits 10 n` is the little-endian digit list, and `Nat.ofDigits 10` reads a little-endian
  list back (zeros in the most significant places contribute nothing). The sorted digit lists
  are written as a counting sort: `sortedDigits order n` lists, for each digit d in `order`,
  as many copies of d as there are in n. With order 0,1,...,9 the little-endian list is
  nondecreasing, so the most significant digits are the largest: this is A004186. With order
  9,8,...,0 the most significant digits are the smallest and the zeros disappear: this is A004185.
* A term is a positive n with A004185(n) dividing A004186(n).
* The phrase: these, refers to the numbers d*10^m*(10^k-1)/9 with 1 < d < 10 and m, k arbitrary;
  this range of d is copied literally from the entry. The natural-number division (10^k-1)/9 is
  exact (it is the repunit with k ones) and 10^k - 1 never underflows.
* Infinitely many is stated as: beyond every bound N there is such a term.
* Remark for the reviewer: a later comment in the entry (Jon E. Schoenfield, Jul 26 2015) already
  asserts, without proof, that infinitely many terms remain. The witnesses used in the proof are
  the numbers 10^(N+2) + 5 (105, 1005, 10005, ...), for which A004186 = 51 * 10^(N+1) and
  A004185 = 15; they are not multiples of 10 and their nonzero digits are not all equal, so they
  are also outside the wider families mentioned in that later comment (in particular the case
  d = 1 is avoided as well).
-/

namespace OMA.S_oeis_a096091

/-- Counting sort of the decimal digits of `n`: for each digit `d` in `order`, as many copies
of `d` as occur among the decimal digits of `n`. -/
def sortedDigits (order : List ℕ) (n : ℕ) : List ℕ :=
  order.flatMap (fun d => List.replicate ((Nat.digits 10 n).count d) d)

/-- A004186: arrange the digits of n in decreasing order (little-endian list is increasing). -/
def A004186 (n : ℕ) : ℕ := Nat.ofDigits 10 (sortedDigits [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] n)

/-- A004185: arrange the digits of n in increasing order, zeros omitted. -/
def A004185 (n : ℕ) : ℕ := Nat.ofDigits 10 (sortedDigits [9, 8, 7, 6, 5, 4, 3, 2, 1, 0] n)

theorem main : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ A004185 n ∣ A004186 n ∧
    ¬ ∃ d m k : ℕ, 1 < d ∧ d < 10 ∧ n = d * 10 ^ m * ((10 ^ k - 1) / 9) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096091

-- END oeis-a096091

-- BEGIN oeis-a096121

/-!
# Full-spectrum rook walks on a two-row board

Mikhail Kurkov conjectured that the number of directed walks visiting every
square of a 2 × n board exactly once is twice n! times A102038(n).
Sources: https://oeis.org/A096121 and https://oeis.org/A102038
Formalization: @KoaOkano
-/

namespace OMA.S_oeis_a096121

def continuant : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n+2 => (n+1) * continuant (n+1) + continuant n

abbrev StarPositions (slots stars : ℕ) := {s : Finset (Fin slots) // s.card = stars}

/-- A run encoding of a directed full-spectrum rook walk on 2 × (m+1).
Let k be the number of columns without a vertical move, so r = m+1-k ≥ 1
columns carry a switch. Record the starting row. A permutation of the board
columns lists the r switch columns in traversal order, followed by the k
remaining columns in the order visited in the starting row. The permutation
of k records their order in the other row.

The switches delimit r+1 alternating horizontal runs. In each row, cut
its ordered list of k unswitched visits into its successive runs, allowing
empty lists. The two subsets give the star positions in the corresponding
stars-and-bars words. Their lengths are k+⌈(r+1)/2⌉-1 and k+⌊(r+1)/2⌋-1,
respectively. To decode, read each run in order and cross vertically in the
next switch column. Reading the switches and intervening runs of any walk
recovers these data uniquely. -/
abbrev RookWalk (m : ℕ) :=
  Σ k : Fin (m+1), Bool × Equiv.Perm (Fin (m+1)) × Equiv.Perm (Fin k.val) ×
    StarPositions ((m+k.val+1)/2) k.val × StarPositions ((m+k.val)/2) k.val

theorem main : ∀ m : ℕ,
    Fintype.card (RookWalk m) = 2 * (m+1).factorial * continuant (m+1) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096121

-- END oeis-a096121

-- BEGIN oeis-a096126

/-!
# A096126: a(n) is the least integer of the form (n^2)!/(n!)^k.

Source: https://oeis.org/A096126
Credit: @agchua

Comment of A096126 (unsigned; the entry is by Amarnath Murthy, Jul 03 2004, edited by Don Reble):
  (n^2)!/(n!)^(n+1) is an integer for every n (see A057599). Hence k >= n+1. Conjecture: k=n+1 only when n is prime or a power of a prime.
The sequence has offset 1. The least integer of the form (n^2)!/(n!)^k is reached at the largest k
with (n!)^k dividing (n^2)!, so the k of the comment is the greatest element of exps n below. The
claim is stated for n ≥ 2: for n = 1 every k works (1!^k = 1), so there is no largest k.
IsPrimePow n (n = p^j with p prime and j ≥ 1) covers both the primes and the powers of primes.
-/

namespace OMA.S_oeis_a096126

/-- The exponents k for which (n!)^k divides (n^2)!. -/
def exps (n : ℕ) : Set ℕ := {k : ℕ | Nat.factorial n ^ k ∣ Nat.factorial (n ^ 2)}

/-- The comment's conjecture, for n ≥ 2: if the largest such k is n + 1, then n is a prime or a
power of a prime. -/
theorem main : ∀ n : ℕ, 2 ≤ n → IsGreatest (exps n) (n + 1) → IsPrimePow n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096126

-- END oeis-a096126

-- BEGIN oeis-a096127

/-!
# OEIS A096127, exact powers of a factorial dividing the square-index factorial
Source: https://oeis.org/A096127 (Murthy, 2004; offset 2).
Credit: @garrytaulu

For n ≥ 2, the largest admissible exponent is n+1 precisely when n+1 is
admissible and n+2 is not. All admissible exponents form an initial segment.
The conjecture in this entry states the forward implication.
-/

namespace OMA.S_oeis_a096127

theorem main : ∀ n : ℕ, 2 ≤ n →
    (n.factorial ^ (n + 1) ∣ (n ^ 2).factorial) →
    ¬ (n.factorial ^ (n + 2) ∣ (n ^ 2).factorial) →
    IsPrimePow n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096127

-- END oeis-a096127

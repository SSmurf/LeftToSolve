import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a219465

/-!
# OEIS A219465: Barker's conjectures for n X 2 arrays of neighbourhood minima of sorted 0..3 arrays

Source: https://oeis.org/A219465 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @marcusbuffett.

Entry A219465 (R. H. Hardin, Nov 20 2012), offset 1: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 n X 2 array.
Formula section:
Empirical: a(n) = (1/20160)*n^8 + (1/1260)*n^7 + (1/480)*n^6 + (4/45)*n^5 - (11/960)*n^4 + (277/180)*n^3 + (7607/5040)*n^2 + (61/70)*n.
Conjectures from _Colin Barker_, Jul 26 2018: (Start)
G.f.: x*(4 - 13*x + 19*x^2 - 7*x^3 - 8*x^4 + 10*x^5 - 2*x^6 - x^7) / (1 - x)^9.
a(n) = 9*a(n-1) - 36*a(n-2) + 84*a(n-3) - 126*a(n-4) + 126*a(n-5) - 84*a(n-6) + 36*a(n-7) - 9*a(n-8) + a(n-9) for n>9.
(End)

Formalization notes:
* An n X 2 array with entries in 0..3 is a map A : Fin n → Fin 2 → Fin 4, row index first. Entries are compared as natural numbers.
* Sorted with lexicographically nondecreasing rows and nondecreasing columns: the rows, each read
  left to right as a list, are nondecreasing in lexicographic order from top to bottom, and the
  columns, each read top to bottom as a list, are nondecreasing in lexicographic order from left to
  right (`IsSorted`).
* The derived array holds at each position the minimum of the element there and of its
  horizontal or antidiagonal neighbours that lie inside the array (`minNb`). The relation
  `nb i j i' j'` says that position (i', j') is (i, j) itself or such a neighbour; the diagonal
  neighbours of (i, j) are (i - 1, j - 1) and (i + 1, j + 1), the antidiagonal ones
  (i - 1, j + 1) and (i + 1, j - 1).
* Counting the arrays of minima of a random sorted array means counting the distinct derived
  arrays as the source ranges over all sorted arrays: a(n) is the cardinality of the image of
  `minNb` on the sorted arrays. This reading reproduces the first terms by direct enumeration
  and every listed term of the entry by an exact transfer-matrix count.
* The statement is the conjunction of Barker's two conjectures: the g.f., as the identity
  A(x) (1 - x)^9 = (the entry's numerator) in the formal power series ring over the rationals with
  A(x) = Sum_{n >= 1} a(n) x^n; and the recurrence, for every n > 9, as an identity of integers.
-/

namespace OMA.S_oeis_a219465

open PowerSeries Finset

/-- Position (i', j') is (i, j) itself or one of its horizontal or antidiagonal neighbours. -/
def nb (i j i' j' : ℕ) : Prop :=
  (i' = i ∧ j' = j) ∨
    (i' = i ∧ (j' + 1 = j ∨ j' = j + 1)) ∨
    ((i' + 1 = i ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' + 1 = j))

instance (i j i' j' : ℕ) : Decidable (nb i j i' j') := by unfold nb; infer_instance

/-- Rows lexicographically nondecreasing from top to bottom, columns lexicographically
nondecreasing from left to right. -/
def IsSorted {r c : ℕ} (A : Fin r → Fin c → Fin 4) : Prop :=
  Monotone (fun i => List.ofFn (A i)) ∧ Monotone (fun j => List.ofFn (fun i => A i j))

instance {r c : ℕ} (A : Fin r → Fin c → Fin 4) : Decidable (IsSorted A) := by
  unfold IsSorted; infer_instance

/-- The array of minima of each element and its neighbours inside the array. -/
def minNb {r c : ℕ} (A : Fin r → Fin c → Fin 4) : Fin r → Fin c → Fin 4 := fun i j =>
  ((univ : Finset (Fin r × Fin c)).filter (fun p => nb i j p.1 p.2)).inf (fun p => A p.1 p.2)

/-- A219465: the number of distinct arrays of neighbourhood minima of sorted n X 2 0..3 arrays. -/
def a (n : ℕ) : ℕ := ((univ.filter (fun A : Fin n → Fin 2 → Fin 4 => IsSorted A)).image minNb).card

/-- Barker's conjectures. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
      X * (4 - 13 * X + 19 * X ^ 2 - 7 * X ^ 3 - 8 * X ^ 4 + 10 * X ^ 5 - 2 * X ^ 6 - X ^ 7) ∧
    ∀ n : ℕ, 9 < n → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a219465

-- END oeis-a219465

-- BEGIN oeis-a219472

/-!
# OEIS A219472: Barker's conjectures for 2 X n arrays of neighbourhood minima of sorted 0..3 arrays

Source: https://oeis.org/A219472 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @marcusbuffett.

Entry A219472 (R. H. Hardin, Nov 20 2012), offset 1: Number of 2 X n arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 2 X n array.
Formula section:
Empirical: a(n) = (1/13440)*n^8 + (1/10080)*n^7 + (1/576)*n^6 + (119/720)*n^5 - (9659/5760)*n^4 + (18247/1440)*n^3 - (50047/2016)*n^2 + (6437/840)*n + 13 for n>3.
Conjectures from _Colin Barker_, Jul 26 2018: (Start)
G.f.: x*(10 - 67*x + 221*x^2 - 413*x^3 + 424*x^4 - 153*x^5 - 91*x^6 + 35*x^7 + 124*x^8 - 129*x^9 + 49*x^10 - 7*x^11) / (1 - x)^9.
a(n) = 9*a(n-1) - 36*a(n-2) + 84*a(n-3) - 126*a(n-4) + 126*a(n-5) - 84*a(n-6) + 36*a(n-7) - 9*a(n-8) + a(n-9) for n>12.
(End)

Formalization notes:
* A 2 X n array with entries in 0..3 is a map A : Fin 2 → Fin n → Fin 4, row index first. Entries are compared as natural numbers.
* Sorted with lexicographically nondecreasing rows and nondecreasing columns: the rows, each read
  left to right as a list, are nondecreasing in lexicographic order from top to bottom, and the
  columns, each read top to bottom as a list, are nondecreasing in lexicographic order from left to
  right (`IsSorted`).
* The derived array holds at each position the minimum of the element there and of its
  horizontal or antidiagonal neighbours that lie inside the array (`minNb`). The relation
  `nb i j i' j'` says that position (i', j') is (i, j) itself or such a neighbour; the diagonal
  neighbours of (i, j) are (i - 1, j - 1) and (i + 1, j + 1), the antidiagonal ones
  (i - 1, j + 1) and (i + 1, j - 1).
* Counting the arrays of minima of a random sorted array means counting the distinct derived
  arrays as the source ranges over all sorted arrays: a(n) is the cardinality of the image of
  `minNb` on the sorted arrays. This reading reproduces the first terms by direct enumeration
  and every listed term of the entry by an exact transfer-matrix count.
* The statement is the conjunction of Barker's two conjectures: the g.f., as the identity
  A(x) (1 - x)^9 = (the entry's numerator) in the formal power series ring over the rationals with
  A(x) = Sum_{n >= 1} a(n) x^n; and the recurrence, for every n > 12, as an identity of integers.
-/

namespace OMA.S_oeis_a219472

open PowerSeries Finset

/-- Position (i', j') is (i, j) itself or one of its horizontal or antidiagonal neighbours. -/
def nb (i j i' j' : ℕ) : Prop :=
  (i' = i ∧ j' = j) ∨
    (i' = i ∧ (j' + 1 = j ∨ j' = j + 1)) ∨
    ((i' + 1 = i ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' + 1 = j))

instance (i j i' j' : ℕ) : Decidable (nb i j i' j') := by unfold nb; infer_instance

/-- Rows lexicographically nondecreasing from top to bottom, columns lexicographically
nondecreasing from left to right. -/
def IsSorted {r c : ℕ} (A : Fin r → Fin c → Fin 4) : Prop :=
  Monotone (fun i => List.ofFn (A i)) ∧ Monotone (fun j => List.ofFn (fun i => A i j))

instance {r c : ℕ} (A : Fin r → Fin c → Fin 4) : Decidable (IsSorted A) := by
  unfold IsSorted; infer_instance

/-- The array of minima of each element and its neighbours inside the array. -/
def minNb {r c : ℕ} (A : Fin r → Fin c → Fin 4) : Fin r → Fin c → Fin 4 := fun i j =>
  ((univ : Finset (Fin r × Fin c)).filter (fun p => nb i j p.1 p.2)).inf (fun p => A p.1 p.2)

/-- A219472: the number of distinct arrays of neighbourhood minima of sorted 2 X n 0..3 arrays. -/
def a (n : ℕ) : ℕ := ((univ.filter (fun A : Fin 2 → Fin n → Fin 4 => IsSorted A)).image minNb).card

/-- Barker's conjectures. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
      X * (10 - 67 * X + 221 * X ^ 2 - 413 * X ^ 3 + 424 * X ^ 4 - 153 * X ^ 5 - 91 * X ^ 6 + 35 * X ^ 7 + 124 * X ^ 8 - 129 * X ^ 9 + 49 * X ^ 10 - 7 * X ^ 11) ∧
    ∀ n : ℕ, 12 < n → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a219472

-- END oeis-a219472

-- BEGIN oeis-a219498

/-!
# A219498: Number of n X 4 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..1 n X 4 array.

Source: https://oeis.org/A219498
Credit: @Salofe

Conjectures from the entry, quoted verbatim:
* R. H. Hardin, in the entry he created (Nov 20 2012): "Empirical: a(n) = (1/6)*n^3 + 1*n^2
  + (23/6)*n - 7 for n>2."
* Colin Barker, Jul 26 2018: "G.f.: x*(4 - 9*x + 14*x^2 - 11*x^3 + 2*x^4 + x^5) / (1 - x)^4."
  and "a(n) = 4*a(n-1) - 6*a(n-2) + 4*a(n-3) - a(n-4) for n>6."

Formalization notes:
* Offset 1, as in the entry (data: 4, 7, 18, 35, 58, 88, ...). The value `a 0` (the empty
  array, counted once) is never used: every claim below is about n ≥ 1 only.
* An n X 4 0..1 array is a function `A : Fin n → Fin 4 → Fin 2`; `A i j` is the entry in row `i`
  (top to bottom) and column `j` (left to right), with the order 0 < 1 on entries. Arrays are
  labelled: they are not identified up to symmetry.
* "Sorted with lexicographically nondecreasing rows and nonincreasing columns" means that the
  rows, each read left to right as a word, are in lexicographically nondecreasing order from top
  to bottom, `Monotone (fun i => toLex (A i))`, and that the columns, each read top to bottom as
  a word, are in lexicographically nonincreasing order from left to right,
  `Antitone (fun j => toLex (fun i => A i j))`. Here `toLex` gives `Fin k → Fin 2` Mathlib's
  lexicographic order `Pi.Lex`, in which the first differing position decides (the leftmost
  entry of a row, the top entry of a column).
* "The minimum value of corresponding elements and their horizontal or vertical neighbors": the
  entry at `(i, j)` of the new array is the minimum of `A i j` and of the entries of `A` at those
  of the cells `(i, j - 1)`, `(i, j + 1)`, `(i - 1, j)`, `(i + 1, j)` that lie inside the array
  (a cell on the border has fewer neighbours; nothing wraps around). It is written as the
  infimum `Finset.inf` in `Fin 2` over this set of cells (`Near i j`); the set always contains
  `(i, j)` itself, so the infimum is the minimum of the listed entries.
* `a n` counts the distinct n X 4 arrays obtained this way from some sorted 0..1 n X 4 array
  (the "random" array ranges over all sorted arrays).
* This reading matches the entry: an exhaustive enumeration of all 0..1 n X 4 arrays, computing
  exactly the definitions below, reproduces the data for n ≤ 4, an enumeration over the arrays
  with sorted rows reproduces it for n ≤ 8, and all five 3 X 4 arrays shown in the entry are
  obtained. Reading the columns as lexicographically nondecreasing instead gives
  4, 9, 42, 149 for n = 1..4.
* Hardin's formula is stated in `ℚ` for every n > 2, as in the entry.
* The g.f. is the ordinary one, Sum_{n>=1} a(n) x^n, stated as an identity of formal power
  series over `ℚ` with the denominator `(1 - x)^4` cleared (it has constant coefficient 1, so it
  is invertible). The coefficient of x^0 is 0 since the sequence starts at n = 1.
* Barker's recurrence is stated in `ℤ` for every n > 6, as in the entry.
-/

namespace OMA.S_oeis_a219498

/-- The rows of `A`, read left to right, are in lexicographically nondecreasing order from top
to bottom, and the columns of `A`, read top to bottom, are in lexicographically nonincreasing
order from left to right. -/
def Sorted {n : ℕ} (A : Fin n → Fin 4 → Fin 2) : Prop :=
  Monotone (fun i => toLex (A i)) ∧ Antitone (fun j => toLex (fun i => A i j))

/-- The cell `p` is the cell `(i, j)` itself or one of its horizontal or vertical neighbours. -/
def Near {n : ℕ} (i : Fin n) (j : Fin 4) (p : Fin n × Fin 4) : Prop :=
  (p.1 = i ∧ p.2 = j) ∨
    (p.1 = i ∧ (p.2.val + 1 = j.val ∨ j.val + 1 = p.2.val)) ∨
    (p.2 = j ∧ (p.1.val + 1 = i.val ∨ i.val + 1 = p.1.val))

/-- The minimum of the entry of `A` at `(i, j)` and of the entries of `A` at the horizontal and
vertical neighbours of `(i, j)` inside the array. -/
noncomputable def nbhdMin {n : ℕ} (A : Fin n → Fin 4 → Fin 2) (i : Fin n) (j : Fin 4) :
    Fin 2 := by
  classical
  exact (Finset.univ.filter (fun p : Fin n × Fin 4 => Near i j p)).inf (fun p => A p.1 p.2)

/-- A219498(n): the number of n X 4 arrays `B` such that, for some sorted 0..1 n X 4 array `A`,
every entry `B i j` is the minimum of `A i j` and its horizontal and vertical neighbours in `A`. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact Fintype.card
    {B : Fin n → Fin 4 → Fin 2 // ∃ A : Fin n → Fin 4 → Fin 2, Sorted A ∧ nbhdMin A = B}

open PowerSeries in
/-- Hardin's formula, Barker's g.f. and Barker's recurrence. -/
theorem main :
    (∀ n : ℕ, 2 < n →
      (a n : ℚ) = (1 / 6) * (n : ℚ) ^ 3 + 1 * (n : ℚ) ^ 2 + (23 / 6) * (n : ℚ) - 7) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 4 =
        X * (4 - 9 * X + 14 * X ^ 2 - 11 * X ^ 3 + 2 * X ^ 4 + X ^ 5) ∧
    (∀ n : ℕ, 6 < n →
      (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a219498

-- END oeis-a219498

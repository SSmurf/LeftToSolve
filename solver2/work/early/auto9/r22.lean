import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a219286

/-!
# OEIS A219286: Barker's conjectures for n X 3 arrays of neighbourhood minima of sorted 0..1 arrays

Source: https://oeis.org/A219286 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @marcusbuffett.

Entry A219286 (R. H. Hardin, Nov 17 2012), offset 1: Number of n X 3 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X 3 array.
Formula section:
Empirical: a(n) = (1/24)*n^4 + (1/4)*n^3 - (1/24)*n^2 + (27/4)*n - 11 for n>2.
Conjectures from _Colin Barker_, Jul 25 2018: (Start)
G.f.: x*(3 - 9*x + 19*x^2 - 23*x^3 + 14*x^4 - 2*x^5 - x^6) / (1 - x)^5.
a(n) = 5*a(n-1) - 10*a(n-2) + 10*a(n-3) - 5*a(n-4) + a(n-5) for n>7.
(End)

Formalization notes:
* An n X 3 array with entries in 0..1 is a map A : Fin n → Fin 3 → Fin 2, row index first. Entries are compared as natural numbers.
* Sorted with lexicographically nondecreasing rows and nondecreasing columns: the rows, each read
  left to right as a list, are nondecreasing in lexicographic order from top to bottom, and the
  columns, each read top to bottom as a list, are nondecreasing in lexicographic order from left to
  right (`IsSorted`).
* The derived array holds at each position the minimum of the element there and of its
  horizontal or vertical neighbours that lie inside the array (`minNb`). The relation
  `nb i j i' j'` says that position (i', j') is (i, j) itself or such a neighbour; the diagonal
  neighbours of (i, j) are (i - 1, j - 1) and (i + 1, j + 1), the antidiagonal ones
  (i - 1, j + 1) and (i + 1, j - 1).
* Counting the arrays of minima of a random sorted array means counting the distinct derived
  arrays as the source ranges over all sorted arrays: a(n) is the cardinality of the image of
  `minNb` on the sorted arrays. This reading reproduces the first terms by direct enumeration
  and every listed term of the entry by an exact transfer-matrix count.
* The statement is the conjunction of Barker's two conjectures: the g.f., as the identity
  A(x) (1 - x)^5 = (the entry's numerator) in the formal power series ring over the rationals with
  A(x) = Sum_{n >= 1} a(n) x^n; and the recurrence, for every n > 7, as an identity of integers.
-/

namespace OMA.S_oeis_a219286

open PowerSeries Finset

/-- Position (i', j') is (i, j) itself or one of its horizontal or vertical neighbours. -/
def nb (i j i' j' : ℕ) : Prop :=
  (i' = i ∧ j' = j) ∨
    (i' = i ∧ (j' + 1 = j ∨ j' = j + 1)) ∨
    (j' = j ∧ (i' + 1 = i ∨ i' = i + 1))

instance (i j i' j' : ℕ) : Decidable (nb i j i' j') := by unfold nb; infer_instance

/-- Rows lexicographically nondecreasing from top to bottom, columns lexicographically
nondecreasing from left to right. -/
def IsSorted {r c : ℕ} (A : Fin r → Fin c → Fin 2) : Prop :=
  Monotone (fun i => List.ofFn (A i)) ∧ Monotone (fun j => List.ofFn (fun i => A i j))

instance {r c : ℕ} (A : Fin r → Fin c → Fin 2) : Decidable (IsSorted A) := by
  unfold IsSorted; infer_instance

/-- The array of minima of each element and its neighbours inside the array. -/
def minNb {r c : ℕ} (A : Fin r → Fin c → Fin 2) : Fin r → Fin c → Fin 2 := fun i j =>
  ((univ : Finset (Fin r × Fin c)).filter (fun p => nb i j p.1 p.2)).inf (fun p => A p.1 p.2)

/-- A219286: the number of distinct arrays of neighbourhood minima of sorted n X 3 0..1 arrays. -/
def a (n : ℕ) : ℕ := ((univ.filter (fun A : Fin n → Fin 3 → Fin 2 => IsSorted A)).image minNb).card

/-- Barker's conjectures. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
      X * (3 - 9 * X + 19 * X ^ 2 - 23 * X ^ 3 + 14 * X ^ 4 - 2 * X ^ 5 - X ^ 6) ∧
    ∀ n : ℕ, 7 < n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a219286

-- END oeis-a219286

-- BEGIN oeis-a219349

/-!
# OEIS A219349: Barker's conjectures for n X 3 arrays of neighbourhood minima of sorted 0..1 arrays

Source: https://oeis.org/A219349 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @marcusbuffett.

Entry A219349 (R. H. Hardin, Nov 18 2012), offset 1: Number of n X 3 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X 3 array.
Formula section:
Empirical: a(n) = (1/24)*n^4 - (1/4)*n^3 + (23/24)*n^2 + (13/4)*n - 8 for n > 3.
Conjectures from _Colin Barker_, Jul 25 2018: (Start)
G.f.: x*(3 - 12*x + 23*x^2 - 25*x^3 + 17*x^4 - 7*x^5 + 3*x^6 - x^7) / (1 - x)^5.
a(n) = 5*a(n-1) - 10*a(n-2) + 10*a(n-3) - 5*a(n-4) + a(n-5) for n > 8.
(End)

Formalization notes:
* An n X 3 array with entries in 0..1 is a map A : Fin n → Fin 3 → Fin 2, row index first. Entries are compared as natural numbers.
* Sorted with lexicographically nondecreasing rows and nondecreasing columns: the rows, each read
  left to right as a list, are nondecreasing in lexicographic order from top to bottom, and the
  columns, each read top to bottom as a list, are nondecreasing in lexicographic order from left to
  right (`IsSorted`).
* The derived array holds at each position the minimum of the element there and of its
  horizontal, vertical, diagonal or antidiagonal neighbours that lie inside the array (`minNb`). The relation
  `nb i j i' j'` says that position (i', j') is (i, j) itself or such a neighbour; the diagonal
  neighbours of (i, j) are (i - 1, j - 1) and (i + 1, j + 1), the antidiagonal ones
  (i - 1, j + 1) and (i + 1, j - 1).
* Counting the arrays of minima of a random sorted array means counting the distinct derived
  arrays as the source ranges over all sorted arrays: a(n) is the cardinality of the image of
  `minNb` on the sorted arrays. This reading reproduces the first terms by direct enumeration
  and every listed term of the entry by an exact transfer-matrix count.
* The statement is the conjunction of Barker's two conjectures: the g.f., as the identity
  A(x) (1 - x)^5 = (the entry's numerator) in the formal power series ring over the rationals with
  A(x) = Sum_{n >= 1} a(n) x^n; and the recurrence, for every n > 8, as an identity of integers.
-/

namespace OMA.S_oeis_a219349

open PowerSeries Finset

/-- Position (i', j') is (i, j) itself or one of its horizontal, vertical, diagonal or antidiagonal neighbours. -/
def nb (i j i' j' : ℕ) : Prop :=
  (i' = i ∧ j' = j) ∨
    (i' = i ∧ (j' + 1 = j ∨ j' = j + 1)) ∨
    (j' = j ∧ (i' + 1 = i ∨ i' = i + 1)) ∨
    ((i' + 1 = i ∧ j' + 1 = j) ∨ (i' = i + 1 ∧ j' = j + 1)) ∨
    ((i' + 1 = i ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' + 1 = j))

instance (i j i' j' : ℕ) : Decidable (nb i j i' j') := by unfold nb; infer_instance

/-- Rows lexicographically nondecreasing from top to bottom, columns lexicographically
nondecreasing from left to right. -/
def IsSorted {r c : ℕ} (A : Fin r → Fin c → Fin 2) : Prop :=
  Monotone (fun i => List.ofFn (A i)) ∧ Monotone (fun j => List.ofFn (fun i => A i j))

instance {r c : ℕ} (A : Fin r → Fin c → Fin 2) : Decidable (IsSorted A) := by
  unfold IsSorted; infer_instance

/-- The array of minima of each element and its neighbours inside the array. -/
def minNb {r c : ℕ} (A : Fin r → Fin c → Fin 2) : Fin r → Fin c → Fin 2 := fun i j =>
  ((univ : Finset (Fin r × Fin c)).filter (fun p => nb i j p.1 p.2)).inf (fun p => A p.1 p.2)

/-- A219349: the number of distinct arrays of neighbourhood minima of sorted n X 3 0..1 arrays. -/
def a (n : ℕ) : ℕ := ((univ.filter (fun A : Fin n → Fin 3 → Fin 2 => IsSorted A)).image minNb).card

/-- Barker's conjectures. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
      X * (3 - 12 * X + 23 * X ^ 2 - 25 * X ^ 3 + 17 * X ^ 4 - 7 * X ^ 5 + 3 * X ^ 6 - X ^ 7) ∧
    ∀ n : ℕ, 8 < n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a219349

-- END oeis-a219349

-- BEGIN oeis-a219367

/-!
# A219367, arrays of local minima

Use the rows as ordered pairs of base-4 digits. Each pair code orders the
two digits lexicographically. Input pairs must be nondecreasing. The two
columns must be lexicographically nondecreasing across their entire length.
A flag records whether the first earlier unequal digit has made that order strict.

The output is the cellwise minimum over the cell and its horizontal and vertical neighbors in an n-by-2 array.
A state stores the preceding pair, current pair, and comparison flag.
The out-of-bounds pair has both digits 4, larger than every input cell.
Choosing the next pair determines the output at the current position.
After each output prefix we retain every possible input state giving that
prefix. Summing over the next output digit counts distinct attainable arrays,
including those obtained from several different input arrays exactly once.

Source: https://oeis.org/A219367
Formalization: @KoaOkano
-/

namespace OMA.S_oeis_a219367

abbrev States := Finset ℕ
def top (v : ℕ) : ℕ := if v = 16 then 4 else v / 4
def bottom (v : ℕ) : ℕ := if v = 16 then 4 else v % 4
def pack (prev cur flag : ℕ) : ℕ := 2*(prev*16+cur) + flag
def prevPair (h : ℕ) : ℕ := h / 32
def curPair (h : ℕ) : ℕ := h / 2 % 16

def output (prev cur next : ℕ) : ℕ :=
  let a := min (top cur) (min (top prev) (top next))
  let b := min (bottom cur) (min (bottom prev) (bottom next))
  4 * min a (bottom cur) + min b (top cur)

def initial : States :=
  ((Finset.range 16).filter fun c => top c ≤ bottom c).image fun c =>
    pack 16 c (if top c < bottom c then 1 else 0)

def following (h : ℕ) (digit : Fin 16) : States :=
  ((Finset.range 16).filter fun c =>
    curPair h ≤ c ∧ (h%2 = 1 ∨ top c ≤ bottom c) ∧
      output (prevPair h) (curPair h) c = digit.val).image fun c =>
        pack (curPair h) c (if h%2 = 1 ∨ top c < bottom c then 1 else 0)

def advance (s : States) (digit : Fin 16) : States := s.biUnion fun h => following h digit

def finalCount (s : States) : ℤ :=
  ((s.image fun h => output (prevPair h) (curPair h) 16).card : ℤ)

def tails : ℕ → States → ℤ
  | 0, s => finalCount s
  | k+1, s => ∑ digit : Fin 16, tails k (advance s digit)

def sequence : ℕ → ℤ
  | 0 => 0
  | n+1 => tails n initial

def lag (d n : ℕ) : ℤ := if d ≤ n then sequence (n-d) else 0
def numerator (n : ℕ) : ℤ := if n = 1 then 4 else if n = 2 then -23 else if n = 3 then 87 else if n = 4 then -215 else if n = 5 then 349 else if n = 6 then -353 else if n = 7 then 219 else if n = 8 then -84 else if n = 9 then 25 else if n = 10 then -6 else 0

theorem main :
    (∀ n : ℕ, lag 0 n - 9*lag 1 n + 36*lag 2 n - 84*lag 3 n + 126*lag 4 n - 126*lag 5 n + 84*lag 6 n - 36*lag 7 n + 9*lag 8 n - lag 9 n = numerator n) ∧
    (∀ k : ℕ, sequence (k+10) = 9*sequence (k+9) - 36*sequence (k+8) + 84*sequence (k+7) - 126*sequence (k+6) + 126*sequence (k+5) - 84*sequence (k+4) + 36*sequence (k+3) - 9*sequence (k+2) + sequence (k+1)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a219367

-- END oeis-a219367

-- BEGIN oeis-a219382

/-!
# OEIS A219382: Barker's conjectures for 2 X n arrays of neighbourhood minima of sorted 0..2 arrays

Source: https://oeis.org/A219382 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @marcusbuffett.

Entry A219382 (R. H. Hardin, Nov 19 2012), offset 1: Number of 2 X n arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 2 X n array.
Formula section:
Empirical: a(n) = (1/24)*n^4 - (1/4)*n^3 + (35/24)*n^2 + (15/4)*n - 9 for n>5.
Conjectures from _Colin Barker_, Jul 26 2018: (Start)
G.f.: x*(6 - 23*x + 39*x^2 - 35*x^3 + 15*x^4 + 5*x^5 - 14*x^6 + 13*x^7 - 6*x^8 + x^9) / (1 - x)^5.
a(n) = 5*a(n-1) - 10*a(n-2) + 10*a(n-3) - 5*a(n-4) + a(n-5) for n>10.
(End)

Formalization notes:
* A 2 X n array with entries in 0..2 is a map A : Fin 2 → Fin n → Fin 3, row index first. Entries are compared as natural numbers.
* Sorted with lexicographically nondecreasing rows and nondecreasing columns: the rows, each read
  left to right as a list, are nondecreasing in lexicographic order from top to bottom, and the
  columns, each read top to bottom as a list, are nondecreasing in lexicographic order from left to
  right (`IsSorted`).
* The derived array holds at each position the minimum of the element there and of its
  horizontal, diagonal or antidiagonal neighbours that lie inside the array (`minNb`). The relation
  `nb i j i' j'` says that position (i', j') is (i, j) itself or such a neighbour; the diagonal
  neighbours of (i, j) are (i - 1, j - 1) and (i + 1, j + 1), the antidiagonal ones
  (i - 1, j + 1) and (i + 1, j - 1).
* Counting the arrays of minima of a random sorted array means counting the distinct derived
  arrays as the source ranges over all sorted arrays: a(n) is the cardinality of the image of
  `minNb` on the sorted arrays. This reading reproduces the first terms by direct enumeration
  and every listed term of the entry by an exact transfer-matrix count.
* The statement is the conjunction of Barker's two conjectures: the g.f., as the identity
  A(x) (1 - x)^5 = (the entry's numerator) in the formal power series ring over the rationals with
  A(x) = Sum_{n >= 1} a(n) x^n; and the recurrence, for every n > 10, as an identity of integers.
-/

namespace OMA.S_oeis_a219382

open PowerSeries Finset

/-- Position (i', j') is (i, j) itself or one of its horizontal, diagonal or antidiagonal neighbours. -/
def nb (i j i' j' : ℕ) : Prop :=
  (i' = i ∧ j' = j) ∨
    (i' = i ∧ (j' + 1 = j ∨ j' = j + 1)) ∨
    ((i' + 1 = i ∧ j' + 1 = j) ∨ (i' = i + 1 ∧ j' = j + 1)) ∨
    ((i' + 1 = i ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' + 1 = j))

instance (i j i' j' : ℕ) : Decidable (nb i j i' j') := by unfold nb; infer_instance

/-- Rows lexicographically nondecreasing from top to bottom, columns lexicographically
nondecreasing from left to right. -/
def IsSorted {r c : ℕ} (A : Fin r → Fin c → Fin 3) : Prop :=
  Monotone (fun i => List.ofFn (A i)) ∧ Monotone (fun j => List.ofFn (fun i => A i j))

instance {r c : ℕ} (A : Fin r → Fin c → Fin 3) : Decidable (IsSorted A) := by
  unfold IsSorted; infer_instance

/-- The array of minima of each element and its neighbours inside the array. -/
def minNb {r c : ℕ} (A : Fin r → Fin c → Fin 3) : Fin r → Fin c → Fin 3 := fun i j =>
  ((univ : Finset (Fin r × Fin c)).filter (fun p => nb i j p.1 p.2)).inf (fun p => A p.1 p.2)

/-- A219382: the number of distinct arrays of neighbourhood minima of sorted 2 X n 0..2 arrays. -/
def a (n : ℕ) : ℕ := ((univ.filter (fun A : Fin 2 → Fin n → Fin 3 => IsSorted A)).image minNb).card

/-- Barker's conjectures. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
      X * (6 - 23 * X + 39 * X ^ 2 - 35 * X ^ 3 + 15 * X ^ 4 + 5 * X ^ 5 - 14 * X ^ 6 + 13 * X ^ 7 - 6 * X ^ 8 + X ^ 9) ∧
    ∀ n : ℕ, 10 < n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a219382

-- END oeis-a219382

-- BEGIN oeis-a219454

/-!
# OEIS A219454: Barker's conjectures for n X 2 arrays of neighbourhood minima of sorted 0..3 arrays

Source: https://oeis.org/A219454 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @marcusbuffett.

Entry A219454 (R. H. Hardin, Nov 20 2012), offset 1: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 n X 2 array.
Formula section:
Empirical: a(n) = (1/40320)*n^8 - (1/2016)*n^7 + (7/2880)*n^6 + (53/720)*n^5 - (6313/5760)*n^4 + (1961/288)*n^3 - (170417/10080)*n^2 + (3393/280)*n + 13 for n>5.
Conjectures from _Colin Barker_, Mar 11 2018: (Start)
G.f.: x*(4 - 32*x + 121*x^2 - 283*x^3 + 459*x^4 - 553*x^5 + 525*x^6 - 411*x^7 + 271*x^8 - 149*x^9 + 71*x^10 - 29*x^11 + 8*x^12 - x^13) / (1 - x)^9.
a(n) = 9*a(n-1) - 36*a(n-2) + 84*a(n-3) - 126*a(n-4) + 126*a(n-5) - 84*a(n-6) + 36*a(n-7) - 9*a(n-8) + a(n-9) for n>14.
(End)

Formalization notes:
* An n X 2 array with entries in 0..3 is a map A : Fin n → Fin 2 → Fin 4, row index first. Entries are compared as natural numbers.
* Sorted with lexicographically nondecreasing rows and nondecreasing columns: the rows, each read
  left to right as a list, are nondecreasing in lexicographic order from top to bottom, and the
  columns, each read top to bottom as a list, are nondecreasing in lexicographic order from left to
  right (`IsSorted`).
* The derived array holds at each position the minimum of the element there and of its
  horizontal, vertical, diagonal or antidiagonal neighbours that lie inside the array (`minNb`). The relation
  `nb i j i' j'` says that position (i', j') is (i, j) itself or such a neighbour; the diagonal
  neighbours of (i, j) are (i - 1, j - 1) and (i + 1, j + 1), the antidiagonal ones
  (i - 1, j + 1) and (i + 1, j - 1).
* Counting the arrays of minima of a random sorted array means counting the distinct derived
  arrays as the source ranges over all sorted arrays: a(n) is the cardinality of the image of
  `minNb` on the sorted arrays. This reading reproduces the first terms by direct enumeration
  and every listed term of the entry by an exact transfer-matrix count.
* The statement is the conjunction of Barker's two conjectures: the g.f., as the identity
  A(x) (1 - x)^9 = (the entry's numerator) in the formal power series ring over the rationals with
  A(x) = Sum_{n >= 1} a(n) x^n; and the recurrence, for every n > 14, as an identity of integers.
-/

namespace OMA.S_oeis_a219454

open PowerSeries Finset

/-- Position (i', j') is (i, j) itself or one of its horizontal, vertical, diagonal or antidiagonal neighbours. -/
def nb (i j i' j' : ℕ) : Prop :=
  (i' = i ∧ j' = j) ∨
    (i' = i ∧ (j' + 1 = j ∨ j' = j + 1)) ∨
    (j' = j ∧ (i' + 1 = i ∨ i' = i + 1)) ∨
    ((i' + 1 = i ∧ j' + 1 = j) ∨ (i' = i + 1 ∧ j' = j + 1)) ∨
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

/-- A219454: the number of distinct arrays of neighbourhood minima of sorted n X 2 0..3 arrays. -/
def a (n : ℕ) : ℕ := ((univ.filter (fun A : Fin n → Fin 2 → Fin 4 => IsSorted A)).image minNb).card

/-- Barker's conjectures. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
      X * (4 - 32 * X + 121 * X ^ 2 - 283 * X ^ 3 + 459 * X ^ 4 - 553 * X ^ 5 + 525 * X ^ 6 - 411 * X ^ 7 + 271 * X ^ 8 - 149 * X ^ 9 + 71 * X ^ 10 - 29 * X ^ 11 + 8 * X ^ 12 - X ^ 13) ∧
    ∀ n : ℕ, 14 < n → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a219454

-- END oeis-a219454

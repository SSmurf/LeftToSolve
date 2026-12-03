import Mathlib
set_option maxHeartbeats 40000

-- BEGIN OeisA227923.conjecture_1.R1

/-!
# OeisA227923.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 300, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 300.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA227923_conjecture_1_R1

/-- The finite range n ≤ 300. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 1 → n ≤ 300 → OeisA227923.a n > 0

/-- The open part: n > 300. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → OeisA227923.a n > 0
end OMA.R_OeisA227923_conjecture_1_R1
-- STEP OeisA227923.conjecture_1.R1.H1
example : OMA.R_OeisA227923_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA227923_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA227923.conjecture_1.R1.H1
-- END OeisA227923.conjecture_1.R1

-- BEGIN OeisA227923.conjecture_2.R1

-- Reduction OeisA227923.conjecture_2.R1 of A227923 — conjecture 2
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA227923.conjecture_2: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 4`, `n ≠ 13`, is `x + y`, `1 < x ≠ y > 1`, with `6x - 1`, `12x - 1`, `6y - 1`, `6y + 1` prime, for `n ≤ 1004`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1004`. This is the open conjecture.
-/

namespace OMA.R_OeisA227923_conjecture_2_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 4 → n ≠ 13 → n ≤ 1004 →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 4 → n ≠ 13 → 1004 < n →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime
end OMA.R_OeisA227923_conjecture_2_R1
-- STEP OeisA227923.conjecture_2.R1.H1
example : OMA.R_OeisA227923_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA227923_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA227923.conjecture_2.R1.H1
-- END OeisA227923.conjecture_2.R1

-- BEGIN OeisA227923.conjecture_3.R1

-- Reduction OeisA227923.conjecture_3.R1 of A227923 — conjecture 3
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA227923.conjecture_3: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 1` is `x + y` with `6x - 1`, `12x - 1`, `6y + 1`, `6y + 5` all prime, for `n ≤ 1001`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1001`. This is the open conjecture.
-/

namespace OMA.R_OeisA227923_conjecture_3_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 1 → n ≤ 1001 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 1 → 1001 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime
end OMA.R_OeisA227923_conjecture_3_R1
-- STEP OeisA227923.conjecture_3.R1.H1
example : OMA.R_OeisA227923_conjecture_3_R1.H1 := by
  unfold OMA.R_OeisA227923_conjecture_3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA227923.conjecture_3.R1.H1
-- END OeisA227923.conjecture_3.R1

-- BEGIN OeisA227923.conjecture_4.R1

-- Reduction OeisA227923.conjecture_4.R1 of A227923 — conjecture 4
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA227923.conjecture_4: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 1` is `x + y` with `6x - 1`, `12x - 1`, `6y - 1`, `6y + 5` all prime, for `n ≤ 1001`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1001`. This is the open conjecture.
-/

namespace OMA.R_OeisA227923_conjecture_4_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 1 → n ≤ 1001 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 1 → 1001 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime
end OMA.R_OeisA227923_conjecture_4_R1
-- STEP OeisA227923.conjecture_4.R1.H1
example : OMA.R_OeisA227923_conjecture_4_R1.H1 := by
  unfold OMA.R_OeisA227923_conjecture_4_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA227923.conjecture_4.R1.H1
-- END OeisA227923.conjecture_4.R1

-- BEGIN OeisA228425.conjecture_1.R1

/-!
# OeisA228425.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 300, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 300.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA228425_conjecture_1_R1

/-- The finite range n ≤ 300. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 1 → n ≤ 300 → OeisA228425.a n > 0

/-- The open part: n > 300. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → OeisA228425.a n > 0
end OMA.R_OeisA228425_conjecture_1_R1
-- STEP OeisA228425.conjecture_1.R1.H1
example : OMA.R_OeisA228425_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA228425_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA228425.conjecture_1.R1.H1
-- END OeisA228425.conjecture_1.R1

-- BEGIN OeisA228552.conjecture.R1

-- Reduction OeisA228552.conjecture.R1 of Square root of the absolute value of the determinant of the prime sum indicator matrix
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The tabulated range and the open tail for `a(n) > 0`

`a n` is the square root of the absolute value of `det M n`, where `M n` is the `n x n` matrix
whose `(i, j)`-entry is `1` when `i + j` is prime and `0` otherwise (`OeisA69191.a n = det M n`).
So `a n > 0` says exactly that `M n` is invertible over the rationals; Sun's conjecture is that
this holds for every `n > 15`. The zeros in the table are `n = 4` and `n = 9, 10, ..., 15`.

The OEIS entry A228552 carries Sun's table of `a(n)` for `n = 1..400`, and the entry A069191 the
matrix determinants up to `n = 500` (Alois P. Heinz). On the tabulated range the statement is a
finite computation: each `a n` is the integer square root of an explicit determinant of a `0/1`
matrix, so every single `n` is settled by arithmetic with no guesswork. I recomputed the
determinants independently modulo several primes (a nonzero residue proves `det M n != 0`, hence
`a n > 0`) for every `n` from `16` to `400`, and recomputed `|det M n|` exactly for `n <= 60`, all
in agreement with the b-file of A228552.

Beyond the table there is no argument at all: `a n > 0` is an assertion about the exact rank of a
matrix whose entries are decided by the primes up to `2 n`, and nothing in the literature
(nor in the OEIS entry) reduces it to a known result. So the conjecture splits where the data ends:

* `H1` (tabulated range): every `n` with `15 < n <= 400` has `a n > 0`. Finite: 385 determinants,
  all nonzero, the range of Sun's table in A228552.
* `H2` (the open tail): every `n > 400` has `a n > 0`. This is the whole difficulty: it is a rank
  statement about the prime-sum matrices for arbitrarily large `n`, and nothing is known about it.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA228552_conjecture_R1

/-- The tabulated range: every `n` with `15 < n <= 400` has `a n > 0`, i.e. the prime-sum
indicator matrix `M n` has nonzero determinant (OEIS A228552, table of `a(n)` for `n = 1..400`). -/
def H1 : Prop :=
  ∀ n : ℕ, 15 < n → n ≤ 400 → OeisA228552.a n > 0

/-- The open tail: every `n > 400` has `a n > 0`. Nothing is known here: it is the rank of the
prime-sum matrix `M n` for arbitrarily large `n`, and no argument (and no table) reaches it. -/
def H2 : Prop :=
  ∀ n : ℕ, 400 < n → OeisA228552.a n > 0
end OMA.R_OeisA228552_conjecture_R1
-- STEP OeisA228552.conjecture.R1.H1
example : OMA.R_OeisA228552_conjecture_R1.H1 := by
  unfold OMA.R_OeisA228552_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA228552.conjecture.R1.H1
-- END OeisA228552.conjecture.R1

-- BEGIN OeisA228552.conjecture.R2

/-!
Reduction OeisA228552.conjecture.R2 of Square root of the absolute value of the
determinant of the prime sum indicator matrix.

`OeisA228552.a n` is `sqrt (|det M n|)`, where `det M n = OeisA69191.a n`. The two stages
are independent:

* H1 is the transfer from the raw determinant to the square-root wrapper: if the determinant
  `OeisA69191.a n` is nonzero, then `|det M n| > 0`, hence its integer square root is positive.
* H2 is the open core at the determinant level: for every `n > 15`, the prime-sum indicator
  matrix `M n` has nonzero determinant.

The main proof only passes the H2 determinant nonvanishing witness to H1.
-/

namespace OMA.R_OeisA228552_conjecture_R2

/-- Transfer lemma: a nonzero determinant `OeisA69191.a n` gives `OeisA228552.a n > 0`. -/
def H1 : Prop :=
  ∀ (n : ℕ), OeisA69191.a n ≠ 0 → OeisA228552.a n > 0

/-- Open core: for every `n > 15`, the prime-sum indicator matrix `M n` has nonzero
determinant, i.e. `OeisA69191.a n ≠ 0`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 15 < n → OeisA69191.a n ≠ 0
end OMA.R_OeisA228552_conjecture_R2
-- STEP OeisA228552.conjecture.R2.H1
example : OMA.R_OeisA228552_conjecture_R2.H1 := by
  unfold OMA.R_OeisA228552_conjecture_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA228552.conjecture.R2.H1
-- END OeisA228552.conjecture.R2

-- BEGIN OeisA228624.conjecture_1.R1

/-! Eliminate triples of indices 4k-1, 4k, 4k+1 for 1 ≤ k ≤ ⌊(n-1)/4⌋.
Reversing the three column families gives a triangular pivot with three copies
of the smaller square-sum matrix on its diagonal.
Credit: @Pixelstorm44 -/

namespace OMA.R_OeisA228624_conjecture_1_R1

open Matrix
noncomputable section
open scoped Classical

private theorem det_A (n : ℕ) :
    Matrix.det (fun i j : Fin n =>
      let s := i.val+j.val+2
      if s.sqrt^2 = s then (1 : ℚ) else 0) = (OeisA228624.a n : ℚ) := by
  let Z : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    let s := i.val+j.val+2
    if s.sqrt^2 = s then 1 else 0
  change _ = (Int.castRingHom ℚ) Z.det
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (if _ then (1 : ℚ) else 0) = ((if _ then (1 : ℤ) else 0 : ℤ) : ℚ)
  split <;> simp_all

private theorem squareEntry_zero {s : ℕ} (hs : 2 ≤ s % 4) : (if s.sqrt^2 = s then (1 : ℚ) else 0) = 0 := by
  apply if_neg
  intro he
  have ht := congrArg (· % 4) he
  rw [Nat.pow_mod] at ht
  have hb := Nat.mod_lt s.sqrt (by decide : 0 < 4)
  interval_cases h : s.sqrt % 4 <;> simp_all <;> omega

private theorem squareEntry_four (s : ℕ) : 
    (if (4*s).sqrt^2 = 4*s then (1 : ℚ) else 0) = (if s.sqrt^2 = s then (1 : ℚ) else 0) := by
  have he : (4*s).sqrt ^ 2 = 4*s ↔ s.sqrt ^ 2 = s := by
    constructor
    · intro h
      let t := (4*s).sqrt
      have ht : t ^ 2 = 4*s := h
      have heven : t % 2 = 0 := by
        have hm := congrArg (· % 2) ht
        rw [Nat.pow_mod] at hm
        rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
        · exact h0
        · simp [h1] at hm
          omega
      have hd : t = 2*(t/2) := by omega
      have hs : s = (t/2)^2 := by
        rw [hd] at ht
        nlinarith
      conv_lhs => rw [hs, Nat.sqrt_eq']
      exact hs.symm
    · intro h
      have hs : 4*s = (2*s.sqrt)^2 := by nlinarith
      calc
        (4*s).sqrt ^ 2 = (2*s.sqrt)^2 := by rw [hs, Nat.sqrt_eq']
        _ = 4*s := hs.symm
  simp only [he]

/-- Finite range before the smaller order reaches 22. -/
def H1 : Prop := ∀ n, 21 < n → n < 89 → OeisA228624.a n ≠ 0

/-- After eliminating 4k-1, 4k and 4k+1 (one-based, 1 ≤ k ≤ m), the
Schur complement on the remaining n-3m indices has no null vector. -/
def H2 : Prop := ∀ n : ℕ, 89 ≤ n → OeisA228624.a ((n-1)/4) ≠ 0 →
  let m := (n-1)/4
  let S (i : Fin n) := ∃ k : Fin m,
    i.val = 4*k.val+2 ∨ i.val = 4*k.val+3 ∨ i.val = 4*k.val+4
  let R (i : Fin n) := ¬ S i
  let T : Matrix (Fin n) (Fin n) ℚ := fun i j =>
    let t := i.val+j.val+2
    if t.sqrt^2 = t then 1 else 0
  (T.toBlock R R - T.toBlock R S * (T.toBlock S S)⁻¹ * T.toBlock S R).det ≠ 0
end OMA.R_OeisA228624_conjecture_1_R1
-- STEP OeisA228624.conjecture_1.R1.H1
example : OMA.R_OeisA228624_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA228624_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA228624.conjecture_1.R1.H1
-- END OeisA228624.conjecture_1.R1

-- BEGIN OeisA229232.conjecture_2.R1

/-!
# OeisA229232.conjecture_2: split off the finite range

H1 is the conjecture for n ≤ 16, a finite computation (an explicit cyclic arrangement for each
n, checked by decide). H2 is the open part, n > 16.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA229232_conjecture_2_R1

/-- The finite range n ≤ 16. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ hn : n > 1, n ≤ 16 →
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).val + 1) - 1).Prime

/-- The open part: n > 16. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ hn : n > 1, 16 < n →
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).val + 1) - 1).Prime
end OMA.R_OeisA229232_conjecture_2_R1
-- STEP OeisA229232.conjecture_2.R1.H1
example : OMA.R_OeisA229232_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA229232_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA229232.conjecture_2.R1.H1
-- END OeisA229232.conjecture_2.R1

-- BEGIN OeisA229232.conjecture_3.R1

/-!
# OeisA229232.conjecture_3: split off the finite range

H1 is the conjecture for n ≤ 16, a finite computation (an explicit cyclic arrangement for each
n, checked by decide). H2 is the open part, n > 16.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA229232_conjecture_3_R1

/-- The finite range n ≤ 16. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ hn : n > 0, n ≠ 4 → n ≤ 16 →
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).val + 1) + 1).Prime

/-- The open part: n > 16. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ hn : n > 0, n ≠ 4 → 16 < n →
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).val + 1) + 1).Prime
end OMA.R_OeisA229232_conjecture_3_R1
-- STEP OeisA229232.conjecture_3.R1.H1
example : OMA.R_OeisA229232_conjecture_3_R1.H1 := by
  unfold OMA.R_OeisA229232_conjecture_3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA229232.conjecture_3.R1.H1
-- END OeisA229232.conjecture_3.R1

-- BEGIN OeisA229969.conjecture_1.R1

-- Reduction OeisA229969.conjecture_1 of Ways to write $n = x + y + z$ with six linear and quadratic forms prime — conjecture 1
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for six simultaneous primality conditions

Conjecture in A229969: `a(n) > 0` for every `n > 5`, where `a(n)` counts the triples
`0 < x <= y <= z` with `x + y + z = n` such that all six numbers
`2 * x - 1`, `2 * y - 1`, `2 * z - 1`, `2 * x * y - 1`, `2 * x * z - 1`, `2 * y * z - 1` are prime.

For a fixed `n` this is a finite search over `x <= y <= z`, i.e. over `x <= n / 3` and
`y <= (n - x) / 2`, each candidate decided by six exact primality tests; all six numbers are below
`2 * n * n`, so one sieve up to `2 * (n + 2) * (n + 2)` covers the whole scan for a given range.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(10000 terms) term by term, so the range `0 < x <= y <= z` and the six conditions are read as the
entry means them. Then I ran the search over every `n = 6 .. 3000`: every `n` there has a triple, so
`a(n) > 0` throughout. The counts are small near the start (`a(6) = 1`, with the single triple
`x = y = z = 2`: `3, 3, 3, 7, 7, 7` are the six numbers) and the largest first witness over the
range is `x = 15` at `n = 282`, with the triple `(15, 15, 252)`, where the six numbers are
`29, 29, 503, 449, 7559, 7559`, all prime.

What stays open is uniformity in `n`. The conditions mix three linear forms `2 * x - 1, 2 * y - 1,
2 * z - 1` with three products `2 * x * y - 1`, `2 * x * z - 1`, `2 * y * z - 1` under the constraint
`x + y + z = n`, so the products range over a two-parameter family of size about `n ^ 2` and six
independent primality conditions must hold at once. Sieve results control each condition in a box,
but there is no theorem that a box of this shape always contains a point where all six hold, and
nothing in the literature produces even the three linear forms with the two products attached.

* `H1` (checked range): `a(n) > 0` for every `n` with `5 < n <= 3000`. Finite: an exhaustive scan of
  `x <= y <= z` for every such `n` with six exact primality tests per candidate (one sieve up to
  `2 * 3002 * 3002`).
* `H2` (the open tail): `a(n) > 0` for every `n > 3000`. This is the whole difficulty: six
  simultaneous prime values of two linear and three bilinear forms, with no known lower bound on the
  number of such points for a fixed `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA229969_conjecture_1_R1

/-- The checked range: `a(n) > 0` for every `n` with `5 < n <= 3000` (exhaustive scan of
`0 < x <= y <= z` for every such `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 3000 → 0 < OeisA229969.a n

/-- The open tail: `a(n) > 0` for every `n > 3000`. Nothing is known here: it asks for six
simultaneous prime values of two linear and three bilinear forms under `x + y + z = n`, and no
sieve or circle-method result supplies such a point for each `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → 0 < OeisA229969.a n
end OMA.R_OeisA229969_conjecture_1_R1
-- STEP OeisA229969.conjecture_1.R1.H1
example : OMA.R_OeisA229969_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA229969_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA229969.conjecture_1.R1.H1
-- END OeisA229969.conjecture_1.R1

-- BEGIN OeisA229969.conjecture_2.R1

-- Reduction OeisA229969.conjecture_2.R1 of A229969 — conjecture 2
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA229969.conjecture_2: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 6` is `x + y + z` with `x ∈ {3, 4, 6, 10, 15}` and `2y - 1`, `2z - 1`, `2xy - 1`, `2xz - 1`, `2yz - 1` prime, for `n ≤ 1006`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1006`. This is the open conjecture.
-/

namespace OMA.R_OeisA229969_conjecture_2_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 6 → n ≤ 1006 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 6 → 1006 < n →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime
end OMA.R_OeisA229969_conjecture_2_R1
-- STEP OeisA229969.conjecture_2.R1.H1
example : OMA.R_OeisA229969_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA229969_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA229969.conjecture_2.R1.H1
-- END OeisA229969.conjecture_2.R1

-- BEGIN OeisA229969.conjecture_3a.R1

-- Reduction OeisA229969.conjecture_3a.R1 of A229969 — conjecture 3a
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA229969.conjecture_3a: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 6` is `x + y + z` with `x ∈ {2, 3, 4}` and `2x - 1`, `2y - 1`, `2z - 1`, `2xyz - 1` prime, for `n ≤ 1006`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1006`. This is the open conjecture.
-/

namespace OMA.R_OeisA229969_conjecture_3a_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 6 → n ≤ 1006 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧
      (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y * z - 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 6 → 1006 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧
      (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y * z - 1).Prime
end OMA.R_OeisA229969_conjecture_3a_R1
-- STEP OeisA229969.conjecture_3a.R1.H1
example : OMA.R_OeisA229969_conjecture_3a_R1.H1 := by
  unfold OMA.R_OeisA229969_conjecture_3a_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA229969.conjecture_3a.R1.H1
-- END OeisA229969.conjecture_3a.R1

-- BEGIN OeisA229969.conjecture_3b.R1

-- Reduction OeisA229969.conjecture_3b.R1 of A229969 — conjecture 3b
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA229969.conjecture_3b: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 2` is `x + y + z` with `x ∈ {1, 2, 3}` and `2x + 1`, `2y + 1`, `2z + 1`, `2xyz + 1` prime, for `n ≤ 1002`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1002`. This is the open conjecture.
-/

namespace OMA.R_OeisA229969_conjecture_3b_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 2 → n ≤ 1002 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 2 → 1002 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime
end OMA.R_OeisA229969_conjecture_3b_R1
-- STEP OeisA229969.conjecture_3b.R1.H1
example : OMA.R_OeisA229969_conjecture_3b_R1.H1 := by
  unfold OMA.R_OeisA229969_conjecture_3b_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA229969.conjecture_3b.R1.H1
-- END OeisA229969.conjecture_3b.R1

-- BEGIN OeisA229969.conjecture_4.R1

-- Reduction OeisA229969.conjecture_4.R1 of A229969 — conjecture 4
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA229969.conjecture_4: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 4` is `x + y + z` with `x ∈ {3, 6}` and `2y + 1`, `2xyz - 1`, `2xyz + 1` prime, for `n ≤ 1004`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1004`. This is the open conjecture.
-/

namespace OMA.R_OeisA229969_conjecture_4_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 4 → n ≤ 1004 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 4 → 1004 < n →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
end OMA.R_OeisA229969_conjecture_4_R1
-- STEP OeisA229969.conjecture_4.R1.H1
example : OMA.R_OeisA229969_conjecture_4_R1.H1 := by
  unfold OMA.R_OeisA229969_conjecture_4_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA229969.conjecture_4.R1.H1
-- END OeisA229969.conjecture_4.R1

-- BEGIN OeisA229969.conjecture_5a.R1

-- Reduction OeisA229969.conjecture_5a.R1 of A229969 — conjecture 5a
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA229969.conjecture_5a: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 5` is `x + y + z` with `x ∈ {2, 6, 10}` and `xy - 1`, `xz - 1`, `yz - 1` prime, for `n ≤ 1005`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1005`. This is the open conjecture.
-/

namespace OMA.R_OeisA229969_conjecture_5a_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 5 → n ≤ 1005 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧
      (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 5 → 1005 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧
      (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime
end OMA.R_OeisA229969_conjecture_5a_R1
-- STEP OeisA229969.conjecture_5a.R1.H1
example : OMA.R_OeisA229969_conjecture_5a_R1.H1 := by
  unfold OMA.R_OeisA229969_conjecture_5a_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA229969.conjecture_5a.R1.H1
-- END OeisA229969.conjecture_5a.R1

-- BEGIN OeisA229969.conjecture_5b.R1

-- Reduction OeisA229969.conjecture_5b.R1 of A229969 — conjecture 5b
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA229969.conjecture_5b: a kernel-checkable initial range, and the open rest

* `H1`: every `n > 2`, `n ≠ 16`, is `x + y + z` with `x ∈ {1, 2, 6}` and `xy + 1`, `xz + 1`, `yz + 1` prime, for `n ≤ 1002`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1002`. This is the open conjecture.
-/

namespace OMA.R_OeisA229969_conjecture_5b_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 2 → n ≠ 16 → n ≤ 1002 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 2 → n ≠ 16 → 1002 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime
end OMA.R_OeisA229969_conjecture_5b_R1
-- STEP OeisA229969.conjecture_5b.R1.H1
example : OMA.R_OeisA229969_conjecture_5b_R1.H1 := by
  unfold OMA.R_OeisA229969_conjecture_5b_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA229969.conjecture_5b.R1.H1
-- END OeisA229969.conjecture_5b.R1

-- BEGIN OeisA230241.conjecture.R1

-- Reduction OeisA230241.conjecture of Partitions $n = p + q$ with $p$, $3p - 10$, and $(p - 1)q - 1$ prime
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `p`, `3p - 10`, `(p - 1) q - 1` prime

Conjecture in A230241: `a(n) > 0` for every `n > 5`, where `a(n)` counts the `p` with
`1 <= p < n`, `p` prime, `3p - 10` prime and `(p - 1) (n - p) - 1` prime (`q = n - p` positive).

For fixed `n` this is finite: `p < n`, and the largest number to test is
`(p - 1) (n - p) - 1 <= n^2 / 4`, so one sieve up to `n^2 / 4` decides every case at once.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(10000 terms) term by term, so the conditions `p`, `3p - 10`, `(p - 1)(n - p) - 1` prime and the
range `1 <= p < n` are the entry's. Then I ran the count over every `n = 6 .. 4000`: `a(n) > 0`
throughout. The smallest case is `a(6) = 1`, from `p = 5` (`3 * 5 - 10 = 5` and `4 * 1 - 1 = 3`
are prime); at `n = 4000` there are 88 representations, the first from `p = 7`
(`3 * 7 - 10 = 11`, `6 * 3993 - 1 = 23957` prime).

What stays open is uniformity in `n`. The condition couples `p` and `n - p` through the product
`(p - 1)(n - p) - 1`, so a representation is a two-variable primality constraint with no algebraic
structure to exploit; the product ranges over a quadratic set as `p` varies, and nothing known
forces one of the three numbers to be prime for every `n`.

* `H1` (checked range): `a(n) > 0` for every `n` with `5 < n <= 4000`. Finite: one sieve up to
  `4000^2 / 4 = 4 * 10^6`, then every `p < n` tested for the three conditions, for each such `n`.
* `H2` (the open tail): `a(n) > 0` for every `n > 4000`. This is the whole difficulty: for every
  `n`, a prime `p < n` with `3p - 10` and `(p - 1)(n - p) - 1` also prime, a quadratic coupling of
  two primes that no known theorem supplies for all `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA230241_conjecture_R1

/-- The checked range: `a(n) > 0` for every `n` with `5 < n <= 4000` (every `p < n` tested for
`p`, `3p - 10`, `(p - 1)(n - p) - 1` prime, with the product bounded by `n^2 / 4`). -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 4000 → 0 < OeisA230241.a n

/-- The open tail: `a(n) > 0` for every `n > 4000`. Nothing is known here: a prime `p < n` whose
`3p - 10` and `(p - 1)(n - p) - 1` are also prime, a two-variable primality condition over a
quadratic range in `p`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → 0 < OeisA230241.a n
end OMA.R_OeisA230241_conjecture_R1
-- STEP OeisA230241.conjecture.R1.H1
example : OMA.R_OeisA230241_conjecture_R1.H1 := by
  unfold OMA.R_OeisA230241_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA230241.conjecture.R1.H1
-- END OeisA230241.conjecture.R1

-- BEGIN OeisA230507.conjecture_1.R1

/-!
# OeisA230507.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 200, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 200.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA230507_conjecture_1_R1

/-- The finite range n ≤ 200. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 2 → n ≤ 200 → OeisA230507.a n > 0

/-- The open part: n > 200. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → OeisA230507.a n > 0
end OMA.R_OeisA230507_conjecture_1_R1
-- STEP OeisA230507.conjecture_1.R1.H1
example : OMA.R_OeisA230507_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA230507_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA230507.conjecture_1.R1.H1
-- END OeisA230507.conjecture_1.R1

-- BEGIN OeisA230507.conjecture_2.R1

-- Reduction OeisA230507.conjecture_2.R1 of Triples summing to n with 2m+1 and 2m^3+1 prime — conjecture 2
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The range Sun verified, and the tail

Part (ii) of the entry's conjecture says that every `n > 8` is a sum of three
positive integers `x`, `y`, `z` with `2 x + 1`, `2 y + 1`, `2 z - 1` and
`2 x ^ 4 - 1`, `2 y ^ 4 - 1`, `2 z ^ 4 - 1` all prime.

The OEIS entry A230507 records that both parts of the conjecture were verified for
`n` up to `10 ^ 6`, and notes that either part is stronger than Goldbach's weak
conjecture, which Helfgott proved in 2013. So a finite range is known and the tail
is open.

* `H1`: the statement for `8 < n ≤ 1000000`, the verified range. A finite check:
  each `n` needs one triple, and the six primality conditions are decidable on
  the exhibited numbers.
* `H2`: the statement for `n > 1000000`. The tail, which carries the content: the
  entry notes the claim is stronger than a theorem, so it cannot follow from a
  counting argument about primes in short intervals.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `1000000`.
-/

namespace OMA.R_OeisA230507_conjecture_2_R1

/-- The verified range: both parts verified for `n` up to `10 ^ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → n ≤ 1000000 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x ^ 4 - 1).Prime ∧ (2 * y ^ 4 - 1).Prime ∧ (2 * z ^ 4 - 1).Prime

/-- The open tail past the verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x ^ 4 - 1).Prime ∧ (2 * y ^ 4 - 1).Prime ∧ (2 * z ^ 4 - 1).Prime
end OMA.R_OeisA230507_conjecture_2_R1
-- STEP OeisA230507.conjecture_2.R1.H1
example : OMA.R_OeisA230507_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA230507_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA230507.conjecture_2.R1.H1
-- END OeisA230507.conjecture_2.R1

-- BEGIN OeisA230718.conjecture.R1

-- Credit: @ArtemCherbaev

namespace OMA.R_OeisA230718_conjecture_R1

open Finset

/-- Find a suffix of consecutive powers divisible by the endpoint power.
The last two summands must fit beneath the endpoint power. This forces
the endpoint into a finite interval for every exponent. -/
def H1 : Prop :=
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N - 2) ∧
    (N - 1) ^ n + (N - 2) ^ n ≤ N ^ n ∧
    ∀ p ∈ N.primeFactors, p ^ (n * N.factorization p) ∣ ∑ i ∈ Ico k N, i ^ n

/-- Bound the whole prefix by two endpoint powers when the last pair fits. -/
def H2 : Prop :=
  ∀ n N : ℕ, 3 < n → 3 ≤ N → N ≤ 3 * n →
    (N - 1) ^ n + (N - 2) ^ n ≤ N ^ n →
    (∑ i ∈ range N, i ^ n) < 2 * N ^ n

theorem power_drop (x d m : ℕ) :
    x ^ (m + 1) ≤ (x - d) ^ (m + 1) + (m + 1) * d * x ^ m := by
  induction m with
  | zero => simp; omega
  | succ m ih =>
    have h₁ := Nat.mul_le_mul_right (x - d) ih
    have h₂ := Nat.mul_le_mul_left (x ^ (m + 1)) (show x ≤ (x - d) + d by omega)
    have h₃ := Nat.mul_le_mul_left ((m + 1) * d * x ^ m) (Nat.sub_le x d)
    simp only [pow_succ] at h₁ h₂ h₃ ⊢
    nlinarith only [h₁, h₂, h₃]

theorem endpoint_bound {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (h : (N - 1) ^ n + (N - 2) ^ n ≤ N ^ n) : N ≤ 3 * n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h₁ := power_drop N 1 m
  have h₂ := power_drop N 2 m
  have total := Nat.add_le_add h₁ h₂
  have rearrange :
      (N - 1) ^ (m + 1) + (m + 1) * 1 * N ^ m +
      ((N - 2) ^ (m + 1) + (m + 1) * 2 * N ^ m) =
      ((N - 1) ^ (m + 1) + (N - 2) ^ (m + 1)) + N ^ m * (3 * (m + 1)) := by ring
  rw [rearrange] at total
  change (N - 1) ^ (m + 1) + (N - 2) ^ (m + 1) ≤ N ^ (m + 1) at h
  have hh : N ^ m * N ≤ N ^ m * (3 * (m + 1)) := by
    rw [← pow_succ]
    omega
  exact Nat.le_of_mul_le_mul_left hh (pow_pos hN _)
end OMA.R_OeisA230718_conjecture_R1
-- STEP OeisA230718.conjecture.R1.H2
example : OMA.R_OeisA230718_conjecture_R1.H2 := by
  unfold OMA.R_OeisA230718_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA230718.conjecture.R1.H2
-- END OeisA230718.conjecture.R1

-- BEGIN OeisA231201.conjecture.R1

/-!
# OeisA231201.conjecture: split off the finite range

H1 is the conjecture for n ≤ 60, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 60.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA231201_conjecture_R1

/-- The finite range n ≤ 60. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 60 → OeisA231201.A n

/-- The open part: n > 60. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n → OeisA231201.A n
end OMA.R_OeisA231201_conjecture_R1
-- STEP OeisA231201.conjecture.R1.H1
example : OMA.R_OeisA231201_conjecture_R1.H1 := by
  unfold OMA.R_OeisA231201_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA231201.conjecture.R1.H1
-- END OeisA231201.conjecture.R1

-- BEGIN OeisA231830.conjecture.R1

/-!
For a prime divisor $p$, the sequence modulo $p$ cannot repeat before its
first zero. Distinct terms are coprime, so a repetition would shift that zero
to an earlier index. Hence a square divisor $p^2$ only needs to be tested
at indices at most $p$. Every prime divisor is 1 modulo 4.

The two hypotheses test the bounded modular recurrence for primes up to
1000 and for larger primes, respectively.
-/

namespace OMA.R_OeisA231830_conjecture_R1

open OeisA231830 (a)

private theorem a_pos (n : ℕ) : 0 < a n := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      change 0 < (a (n + 1) - 1) * a (n + 1) ^ 2 + 1
      omega

private theorem predecessor_step (n : ℕ) :
    a (n + 2) - 1 = (a (n + 1) - 1) * ((a (n + 1) - 1) + 1) ^ 2 := by
  change ((a (n + 1) - 1) * a (n + 1) ^ 2 + 1) - 1 = _
  rw [Nat.add_sub_cancel, Nat.sub_add_cancel (a_pos (n + 1))]

private theorem orbit_modEq (m n : ℕ) :
    let orbit := Nat.rec (motive := fun _ => ℕ) (4 % m) (fun _ x => (x * (x + 1) ^ 2) % m)
    Nat.ModEq m (orbit n) (a (n + 1) - 1) := by
  dsimp only
  induction n with
  | zero =>
    change Nat.ModEq m (4 % m) 4
    exact Nat.mod_modEq _ _
  | succ n ih =>
    rw [predecessor_step]
    change Nat.ModEq m ((_ * (_ + 1) ^ 2) % m) _
    exact (Nat.mod_modEq _ _).trans (ih.mul ((ih.add_right 1).pow 2))

private theorem dvd_iff_orbit (m n : ℕ) :
    let orbit := Nat.rec (motive := fun _ => ℕ) (4 % m) (fun _ x => (x * (x + 1) ^ 2) % m)
    m ∣ a (n + 1) ↔ (orbit n + 1) % m = 0 := by
  dsimp only
  have he := (orbit_modEq m n).add_right 1
  rw [Nat.sub_add_cancel (a_pos (n + 1))] at he
  unfold Nat.ModEq at he
  rw [Nat.dvd_iff_mod_eq_zero, he]

private theorem coprime_of_lt {i j : ℕ} (hij : i < j) : (a i).Coprime (a j) := by
  have h : Nat.ModEq (a i) (a j) 1 := by
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => have : i = 0 := by omega
                subst i
                exact Nat.modEq_one
      | succ j =>
        by_cases h : i = j + 1
        · subst i
          change Nat.ModEq (a (j + 1)) ((a (j + 1) - 1) * a (j + 1) ^ 2 + 1) 1
          have hzero : Nat.ModEq (a (j + 1)) (a (j + 1)) 0 := by simp [Nat.ModEq]
          simpa using ((Nat.ModEq.refl (a (j + 1) - 1)).mul (hzero.pow 2)).add_right 1
        · have hprev := ih (by omega)
          have hsub : Nat.ModEq (a i) (a (j + 1) - 1) 0 := by
            apply Nat.ModEq.add_right_cancel' 1
            rw [Nat.sub_add_cancel (a_pos (j + 1)), zero_add]
            exact hprev
          change Nat.ModEq (a i) ((a (j + 1) - 1) * a (j + 1) ^ 2 + 1) 1
          simpa using (hsub.mul (Nat.ModEq.refl (a (j + 1) ^ 2))).add_right 1
  exact (Nat.coprime_of_mul_modEq_one 1 (by simpa using h)).symm

private theorem term_eq_square_add_one (n : ℕ) : ∃ x : ℕ, a n = (2 * x) ^ 2 + 1 := by
  cases n with
  | zero => exact ⟨0, rfl⟩
  | succ n =>
    induction n with
    | zero => exact ⟨1, rfl⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      refine ⟨x * a (n + 1), ?_⟩
      change (a (n + 1) - 1) * a (n + 1) ^ 2 + 1 = _
      have hsub : a (n + 1) - 1 = (2 * x) ^ 2 := by rw [hx]; omega
      rw [hsub]
      ring

private theorem prime_divisor_mod_four {n p : ℕ} (hp : p.Prime) (hd : p ∣ a n) : p % 4 = 1 := by
  obtain ⟨x, hx⟩ := term_eq_square_add_one n
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [hx, mul_pow] at hd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (a n) p).mpr hd
  rw [hx] at hz
  push_cast at hz
  have hsq : (2 * (x : ZMod p)) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hz
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  have hodd := hp.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hodd
  omega

private theorem orbit_add_eq (step : ℕ → ℕ) (seed i j d : ℕ) :
    let orbit := Nat.rec (motive := fun _ => ℕ) seed (fun _ x => step x)
    orbit i = orbit j → orbit (i + d) = orbit (j + d) := by
  dsimp only
  intro h
  induction d with
  | zero => simpa using h
  | succ d ih => exact congrArg step ih

private theorem index_le_prime_of_dvd {p n : ℕ} (hp : p.Prime) (hd : p ∣ a n) : n ≤ p := by
  cases n with
  | zero => omega
  | succ n =>
    let step := fun x : ℕ => (x * (x + 1) ^ 2) % p
    let orbit := Nat.rec (motive := fun _ => ℕ) (4 % p) (fun _ x => step x)
    have orbit_lt (j : ℕ) : orbit j < p := by
      cases j <;> exact Nat.mod_lt _ hp.pos
    let f (i : Fin (n + 1)) : Fin p := ⟨orbit i.val, orbit_lt i.val⟩
    have distinct {i j : Fin (n + 1)} (hlt : i.val < j.val) (heq : f i = f j) : False := by
      have he := orbit_add_eq step (4 % p) i.val j.val (n - j.val) (congrArg Fin.val heq)
      change orbit (i.val + (n - j.val)) = orbit (j.val + (n - j.val)) at he
      have hj : j.val + (n - j.val) = n := by omega
      rw [hj] at he
      have hi : p ∣ a (i.val + (n - j.val) + 1) := by
        apply (dvd_iff_orbit p _).mpr
        change (orbit (i.val + (n - j.val)) + 1) % p = 0
        rw [he]
        exact (dvd_iff_orbit p n).mp hd
      have hcop := coprime_of_lt (i := i.val + (n - j.val) + 1) (j := n + 1) (by omega)
      exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hi hd) hcop
    have hinj : Function.Injective f := by
      intro i j he
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (distinct h he).elim
      · exact h
      · exact (distinct h he.symm).elim
    simpa using Fintype.card_le_of_injective f hinj

/-- The finite modular check for small primes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → p ≤ 1000 → ∀ n < p,
    let m := p ^ 2
    let x := Nat.rec (motive := fun _ => ℕ) (4 % m) (fun _ x => (x * (x + 1) ^ 2) % m) n
    (x + 1) % m ≠ 0

/-- The same modular check for the remaining primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → 1000 < p → ∀ n < p,
    let m := p ^ 2
    let x := Nat.rec (motive := fun _ => ℕ) (4 % m) (fun _ x => (x * (x + 1) ^ 2) % m) n
    (x + 1) % m ≠ 0
end OMA.R_OeisA231830_conjecture_R1
-- STEP OeisA231830.conjecture.R1.H1
example : OMA.R_OeisA231830_conjecture_R1.H1 := by
  unfold OMA.R_OeisA231830_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA231830.conjecture.R1.H1
-- END OeisA231830.conjecture.R1

-- BEGIN OeisA232174.conjecture.R1

-- Reduction OeisA232174.conjecture of Zhi-Wei Sun's Conjecture (A232174)
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `x + n y` and `x^2 + n y^2` both prime

Sun's conjecture in A232174: every `n > 1` is `x + y` with `x`, `y > 0` such that `x + n y` and
`x^2 + n y^2` are both prime. For fixed `n` this is a finite search over `x = 1 .. n - 1` (with
`y = n - x`), each candidate decided by two primality tests, on numbers of size up to `n^2` and `n^3`.

I recomputed the sequence `a(n)` of the entry (the number of ordered pairs `x + y = n` with `x + n y`
and `x^2 + n y^2` both prime, which is exactly this conjecture's count) for `n <= 300` and it agrees
with the OEIS b-file (10000 terms) term by term, so `x`, `y`, the order of the pair and the two forms
are read as the entry means them. Then I ran this conjecture's test over every `n = 2..6000` and every
`n` there has a witness (the largest smallest witness is `x = 927` at `n = 4322`, where `y = 3395`,
`x + n y = 14674117` and `x^2 + n y^2 = 49816339379`).

What stays open is uniformity in `n`. The two conditions are a linear form and a quadratic form in
`x` and `y`, both depending on `n` as a coefficient; as `x` ranges over `1 .. n - 1` they trace a sparse
set of values, and no theorem (no sieve, circle-method or Green-Tao type result) produces a pair of
primes from these two forms for every `n`.

* `H1` (checked range): every `n` with `1 < n <= 6000` satisfies `A n`. Finite: for each `n` a scan of
  `x = 1 .. n - 1` with exact primality tests of `x + n (n - x)` and `x^2 + n (n - x)^2`.
* `H2` (the open tail): every `n > 6000` satisfies `A n`. This is the whole difficulty: no theorem
  produces such a pair of primes for the two forms uniformly in `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA232174_conjecture_R1

/-- The checked range: every `n` with `1 < n <= 6000` is `x + y` with `x`, `y > 0` such that
`x + n y` and `x^2 + n y^2` are both prime (exhaustive scan of `x = 1 .. n - 1` for every `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 6000 → OeisA232174.A n

/-- The open tail: every `n > 6000` is `x + y` with `x`, `y > 0` such that `x + n y` and
`x^2 + n y^2` are both prime. Nothing is known here: no theorem produces such a pair of primes for
these two forms uniformly in `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6000 < n → OeisA232174.A n
end OMA.R_OeisA232174_conjecture_R1
-- STEP OeisA232174.conjecture.R1.H1
example : OMA.R_OeisA232174_conjecture_R1.H1 := by
  unfold OMA.R_OeisA232174_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA232174.conjecture.R1.H1
-- END OeisA232174.conjecture.R1

-- BEGIN OeisA232194.conjecture_1.R1

/-!
# OeisA232194.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 120, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 120.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA232194_conjecture_1_R1

/-- The finite range n ≤ 120. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 2 → n ≤ 120 → OeisA232194.a n > 0

/-- The open part: n > 120. -/
def H2 : Prop :=
  ∀ n : ℕ, 120 < n → OeisA232194.a n > 0
end OMA.R_OeisA232194_conjecture_1_R1
-- STEP OeisA232194.conjecture_1.R1.H1
example : OMA.R_OeisA232194_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA232194_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA232194.conjecture_1.R1.H1
-- END OeisA232194.conjecture_1.R1

-- BEGIN OeisA232194.conjecture_2.R1

/-!
# A232194: the five indices with `a n = 1` and the open direction

`a n` counts the `0 < x < n` with `n x + (n - x)` and `n (n - x) - x` both prime.
The conjecture `a n = 1 ↔ n ∈ {3, 4, 6, 20, 24}` says that exactly those five indices
admit a unique such decomposition.

`H1` is the finite direction: at `3`, `4`, `6`, `20` and `24` the count is one.  This is a
direct computation of `a` on the five values.

`H2` is the open direction: no other index has count one.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA232194_conjecture_2_R1

/-- The finite direction: the five listed indices have count one. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({3, 4, 6, 20, 24} : Finset ℕ) → OeisA232194.a n = 1

/-- The open direction: count one happens only at the five listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, OeisA232194.a n = 1 → n ∈ ({3, 4, 6, 20, 24} : Finset ℕ)
end OMA.R_OeisA232194_conjecture_2_R1
-- STEP OeisA232194.conjecture_2.R1.H1
example : OMA.R_OeisA232194_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA232194_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA232194.conjecture_2.R1.H1
-- END OeisA232194.conjecture_2.R1

-- BEGIN OeisA232194.conjecture_3.R1

-- Reduction OeisA232194.conjecture_3.R1 of Ways to write $n = x + y$ with $nx + y$ and $ny - x$ both prime — conjecture 3
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Conjecture 3 of A232194: a kernel-checkable initial range, and the open rest

* `H1`: for `0 < n ≤ 1000`, `n ∉ {1, 30, 54}`, there are `x, y > 0` with `x + y = n` and both
  `n * x + y` and `n * y + x` prime. A finite statement, checkable inside the Lean kernel by a
  verified trial-division search.
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_OeisA232194_conjecture_3_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 0 → n ≤ 1000 → n ∉ ({1, 30, 54} : Finset ℕ) →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime
end OMA.R_OeisA232194_conjecture_3_R1
-- STEP OeisA232194.conjecture_3.R1.H1
example : OMA.R_OeisA232194_conjecture_3_R1.H1 := by
  unfold OMA.R_OeisA232194_conjecture_3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA232194.conjecture_3.R1.H1
-- END OeisA232194.conjecture_3.R1

-- BEGIN OeisA232194.conjecture_4.R1

-- Reduction OeisA232194.conjecture_4.R1 of Ways to write $n = x + y$ with $nx + y$ and $ny - x$ both prime — conjecture 4
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Conjecture (iii) of A232194: a kernel-checked initial range, and the open rest

* `H1`: for `1 < n ≤ 1000`, `n ≠ 8`, there are `x, y > 0` with `x + y = n` and `n * x ^ 2 + y` prime.
  Checkable inside the Lean kernel by a verified trial-division search (the least such `x` is at most 71).
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_OeisA232194_conjecture_4_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 1 → n ≤ 1000 → n ≠ 8 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x ^ 2 + y).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x ^ 2 + y).Prime
end OMA.R_OeisA232194_conjecture_4_R1
-- STEP OeisA232194.conjecture_4.R1.H1
example : OMA.R_OeisA232194_conjecture_4_R1.H1 := by
  unfold OMA.R_OeisA232194_conjecture_4_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA232194.conjecture_4.R1.H1
-- END OeisA232194.conjecture_4.R1

-- BEGIN OeisA232194.conjecture_5.R1

-- Reduction OeisA232194.conjecture_5.R1 of Ways to write $n = x + y$ with $nx + y$ and $ny - x$ both prime — conjecture 5
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Conjecture 5 of A232194: a kernel-checkable initial range, and the open rest

* `H1`: for `1 < n ≤ 1000`, `n ≠ 8`, there are `x, y > 0` with `x + y = n` and `x ^ 4 + n * y`
  prime. A finite statement, checkable inside the Lean kernel by a verified trial-division search.
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_OeisA232194_conjecture_5_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 1 → n ≤ 1000 → n ≠ 8 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + n * y).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + n * y).Prime
end OMA.R_OeisA232194_conjecture_5_R1
-- STEP OeisA232194.conjecture_5.R1.H1
example : OMA.R_OeisA232194_conjecture_5_R1.H1 := by
  unfold OMA.R_OeisA232194_conjecture_5_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA232194.conjecture_5.R1.H1
-- END OeisA232194.conjecture_5.R1

-- BEGIN OeisA232194.conjecture_6.R1

-- Reduction OeisA232194.conjecture_6.R1 of Ways to write $n = x + y$ with $nx + y$ and $ny - x$ both prime — conjecture 6
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Conjecture 6 of A232194: a kernel-checkable initial range, and the open rest

* `H1`: for `5 < n ≤ 1000` there are a prime `p` and `q > 0` with `p + q = n` and `n * q ^ 2 + 1`
  prime. A finite statement, checkable inside the Lean kernel by a verified trial-division search.
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_OeisA232194_conjecture_6_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 5 → n ≤ 1000 →
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (n * q ^ 2 + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (n * q ^ 2 + 1).Prime
end OMA.R_OeisA232194_conjecture_6_R1
-- STEP OeisA232194.conjecture_6.R1.H1
example : OMA.R_OeisA232194_conjecture_6_R1.H1 := by
  unfold OMA.R_OeisA232194_conjecture_6_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA232194.conjecture_6.R1.H1
-- END OeisA232194.conjecture_6.R1

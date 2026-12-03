import Mathlib
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
set_option maxHeartbeats 40000

-- ANC S oeis-a126241
section

/-!
# OEIS A126241: Terras's coefficient stopping time conjecture

Source: https://oeis.org/A126241
With `T(n) = n/2` for even `n` and `(3n+1)/2` for odd `n`, the dropping (stopping) time of `n`
is the least `d ≥ 1` with `T^d(n) < n`. Terras's coefficient stopping time `τ(n)` is the least
`d` with `3^u / 2^d < 1`, where `u` is the number of odd steps among the first `d` steps from
`n`. Clearly `τ(n) ≤` the dropping time; Terras conjectured (Conjecture 2.9) that they are
equal for `n ≥ 2`.

Conventions. Both are stated as "least such `d`" predicates; the conjecture says that for
every `n ≥ 2` and `d`, `d` is the dropping time of `n` iff it is the coefficient stopping time
(in particular `n` has a finite dropping time iff it has a finite coefficient stopping time).

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a126241

/-- The Terras map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd iterates among `n, T n, …, T^(d-1) n`. -/
def oddSteps (n d : ℕ) : ℕ := ((Finset.range d).filter fun j => T^[j] n % 2 = 1).card

/-- `d` is the dropping time of `n`. -/
def IsDropTime (n d : ℕ) : Prop := 1 ≤ d ∧ T^[d] n < n ∧ ∀ e, 1 ≤ e → e < d → n ≤ T^[e] n

/-- `d` is the coefficient stopping time of `n`. -/
def IsCoefTime (n d : ℕ) : Prop :=
  3 ^ oddSteps n d < 2 ^ d ∧ ∀ e < d, 2 ^ e ≤ 3 ^ oddSteps n e

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ d : ℕ, IsDropTime n d ↔ IsCoefTime n d := by
  sorry

end OMA.S_oeis_a126241


end

-- BEGIN oeis-a126241.R1
section

/-! Terras's inequality: after `d` steps of the Terras map with `u` odd steps among them,
`3^u * n ≤ 2^d * T^d(n)`, since `T^d(n) = (3^u n + c) / 2^d` with `c ≥ 0`. It gives the two
classical halves of the conjecture for every `n ≥ 2`: a dropping time `d` has coefficient
`3^u / 2^d < 1` (so the coefficient stopping time is at most the dropping time), and before a
coefficient stopping time `d` the orbit never goes below `n`. The open rest is the reverse
inequality in each direction: no earlier coefficient drop before the dropping time, and an
actual drop of the orbit at the coefficient stopping time. -/

namespace OMA.R_oeis_a126241_R1

open OMA.S_oeis_a126241

/-- The classical halves, from Terras's inequality `3^u n ≤ 2^d T^d(n)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : ℕ,
    (IsDropTime n d → 3 ^ oddSteps n d < 2 ^ d) ∧
    (IsCoefTime n d → 1 ≤ d ∧ ∀ e, 1 ≤ e → e < d → n ≤ T^[e] n)

/-- The open rest of Terras's Conjecture 2.9. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : ℕ,
    (IsDropTime n d → ∀ e < d, 2 ^ e ≤ 3 ^ oddSteps n e) ∧
    (IsCoefTime n d → T^[d] n < n)
end OMA.R_oeis_a126241_R1
end
-- STEP oeis-a126241.R1.H1
example : OMA.R_oeis_a126241_R1.H1 := by
  unfold OMA.R_oeis_a126241_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a126241.R1.H1
-- END oeis-a126241.R1

-- ANC S oeis-a139804
section

/-!
# A139804: Smallest m such that (3^n)! + m is prime

Source: https://oeis.org/A139804

Conjecture (OEIS A139804):
There are no composite numbers in this sequence; that is, for every `n : ℕ`, the least
positive integer `m` such that `(3^n)! + m` is prime is either `1` or a prime number.

Conventions:
- Offset: `0`; first terms: `a(0) = 1`, `a(1) = 1`, `a(2) = 17`, `a(3) = 1`,
  `a(4) = 701`, `a(5) = 1367`, ...
- Minimality is expressed via a predicate `IsLeastValid` to avoid `Nat.find`.
- For `m ≥ 1`, being noncomposite is equivalent to `m = 1 ∨ Nat.Prime m`.
-/

namespace OMA.S_oeis_a139804

/-- Predicate stating that `m ≥ 1` and `(3^n)! + m` is prime. -/
def IsValid (n m : ℕ) : Prop :=
  1 ≤ m ∧ Nat.Prime ((3 ^ n).factorial + m)

/-- Predicate stating that `m = a(n)` is the least positive integer with `(3^n)! + m` prime
(OEIS A139804). -/
def IsLeastValid (n m : ℕ) : Prop :=
  IsValid n m ∧ ∀ j : ℕ, IsValid n j → m ≤ j

/-- Conjecture: every term of OEIS A139804 is either `1` or prime (no composite terms). -/
theorem main :
    ∀ n m : ℕ, IsLeastValid n m → m = 1 ∨ Nat.Prime m := by
  sorry

end OMA.S_oeis_a139804


end

-- BEGIN oeis-a139804.R1
section

/-! A139804 split into the factorial divisibility obstruction and a prime-gap bound.

Put `N = 3^n`. If `N! + m` is prime and `m > 1`, then no prime `q ≤ N` divides `m`: such a `q`
divides `N!`, hence `N! + m`, and `q ≤ m < N! + m`. So every prime factor of `m` exceeds `N`,
and a composite `m` is at least `(N + 1)^2` (its least prime factor squared). That is `H1`, the
classical argument for Fortunate-type numbers, valid for every `n`; it is not progress on the
conjecture.

`H2` is the open rest, a prime-gap statement: the least `m ≥ 1` with `(3^n)! + m` prime is
below `(3^n + 1)^2`. Together they force the least `m` to be `1` or prime.
-/

namespace OMA.R_oeis_a139804_R1

open OMA.S_oeis_a139804

/-- Every prime factor of a valid `m > 1` exceeds `3^n`; a composite valid `m` is at least
`(3^n + 1)^2`. -/
def H1 : Prop := ∀ n m : ℕ, IsValid n m → m ≠ 1 →
  (∀ q : ℕ, q.Prime → q ∣ m → 3 ^ n < q) ∧ (m.Prime ∨ (3 ^ n + 1) ^ 2 ≤ m)

/-- The open rest: the least valid `m` is below `(3^n + 1)^2`. -/
def H2 : Prop := ∀ n m : ℕ, IsLeastValid n m → m < (3 ^ n + 1) ^ 2
end OMA.R_oeis_a139804_R1
end
-- STEP oeis-a139804.R1.H1
example : OMA.R_oeis_a139804_R1.H1 := by
  unfold OMA.R_oeis_a139804_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a139804.R1.H1
-- END oeis-a139804.R1

-- ANC S oeis-a144743
section

/-!
# A144743: Recurrence sequence a(n) = a(n-1)^2 - a(n-1) - 1, a(0) = 3

Source: https://oeis.org/A144743

Conjecture (Jianing Song, Mar 19 2022):
Sequences A130282 and A144743 are disjoint.
Here A130282 consists of integers `m` for which there exists an integer `k` with `1 < k < m - 1`
such that `(m^2 - 1) * (k^2 - 1) + 1` is a perfect square.

Conventions:
- Offset: `0`, with `a 0 = 3`, `a 1 = 5`, `a 2 = 19`, `a 3 = 341`, ...
- Values are defined in `ℤ` to avoid natural-number subtraction pitfalls.
-/

namespace OMA.S_oeis_a144743

/-- The sequence A144743: `a 0 = 3` and `a (n + 1) = a n ^ 2 - a n - 1`. -/
def a : ℕ → ℤ
  | 0 => 3
  | n + 1 => a n ^ 2 - a n - 1

/-- Conjecture (Jianing Song): no term of A144743 belongs to A130282. -/
theorem main :
    ∀ n : ℕ, ¬ ∃ k : ℤ, 1 < k ∧ k < a n - 1 ∧
      ∃ s : ℤ, s ^ 2 = (a n ^ 2 - 1) * (k ^ 2 - 1) + 1 := by
  sorry

end OMA.S_oeis_a144743


end

-- BEGIN oeis-a144743.R2
section

/-!
# OEIS A144743 and A130282: reduction to a tree of triples

Write `A = a n`. A pair `(k, s)` with `1 < k < A - 1` and `s² = (A² - 1)(k² - 1) + 1` gives, with
`c = A k - |s|`, a triple `(x, y, A)`, `2 ≤ x ≤ y ≤ A`, solving the symmetric equation
`x² + y² + z² = 2 x y z + 2`.

Vieta descent: replacing the largest entry `z` of such a triple by `2 x y - z` gives a smaller
triple, and the descent stops exactly at a root `(j, j + 1, 2 j² + 2 j - 1)` with `j ≥ 2`. So every
triple is obtained from a root by a word of the two upward moves
`(x, y, z) ↦ (y, z, 2 y z - x)` (`false`) and `(x, y, z) ↦ (x, z, 2 x z - y)` (`true`);
this is `complete` below, and `main` deduces that the conjecture says: no `a n` is the largest
entry of such a triple.

For a fixed word the largest entry is a polynomial in `j`, so each word is one family.

* `H1`: all words for `n < 8`, and the words of length at most `9` for every `n`.
* `H2`: the words of length at least `10` for `n ≥ 8`.
-/

namespace OMA.R_oeis_a144743_R2
open OMA.S_oeis_a144743

private theorem a_ge (n : ℕ) : 3 ≤ a n := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    simp only [a]
    nlinarith [mul_nonneg (sub_nonneg.mpr ih) (by linarith : (0 : ℤ) ≤ a n + 2)]

/-- A solution `k` gives a sorted triple with largest entry `A`. -/
private theorem triple_of_sol (A k s : ℤ) (hA : 3 ≤ A) (hk1 : 1 < k) (hk2 : k < A - 1)
    (hs : s ^ 2 = (A ^ 2 - 1) * (k ^ 2 - 1) + 1) :
    ∃ x y : ℤ, 2 ≤ x ∧ x ≤ y ∧ y ≤ A ∧ x ^ 2 + y ^ 2 + A ^ 2 = 2 * x * y * A + 2 := by
  obtain ⟨s0, hs0, hs0'⟩ : ∃ s0 : ℤ, 0 ≤ s0 ∧ s0 ^ 2 = (A ^ 2 - 1) * (k ^ 2 - 1) + 1 :=
    ⟨|s|, abs_nonneg s, by rw [sq_abs]; exact hs⟩
  have hkA : k ≤ A := by linarith
  have hAk : 0 ≤ A * k := mul_nonneg (by linarith) (by linarith)
  have hlt : s0 < A * k := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_self_le_mul_self hAk h, mul_self_nonneg A, mul_self_nonneg k]
  obtain ⟨c, hc⟩ : ∃ c : ℤ, s0 = A * k - c := ⟨A * k - s0, by ring⟩
  have rel : c ^ 2 - 2 * A * k * c + A ^ 2 + k ^ 2 - 2 = 0 := by
    rw [hc] at hs0'
    linear_combination hs0'
  have hc1 : 1 ≤ c := by linarith
  have hcne : c ≠ 1 := by
    intro h1
    rw [h1] at rel
    have h2 : 2 ≤ A - k := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℤ) ≤ A - k + 2)]
  have hc2 : 2 ≤ c := by omega
  have hcA : c < A := by
    by_contra h
    rw [not_lt] at h
    have h3 : s0 ≤ A * (k - 1) := by rw [hc]; nlinarith
    have h4 := mul_self_le_mul_self hs0 h3
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ k - 2) (mul_self_nonneg A),
      mul_self_le_mul_self (by linarith : (0 : ℤ) ≤ k) hkA]
  rcases le_total k c with h | h
  · exact ⟨k, c, by linarith, h, le_of_lt hcA, by linear_combination rel⟩
  · exact ⟨c, k, hc2, h, hkA, by linear_combination rel⟩

/-- Vieta descent: every sorted triple with entries at least `2` comes from a root by a word of
upward moves. -/
private theorem complete : ∀ (m : ℕ) (x y z : ℤ), z.toNat = m → 2 ≤ x → x ≤ y → y ≤ z →
    x ^ 2 + y ^ 2 + z ^ 2 = 2 * x * y * z + 2 →
    ∃ (w : List Bool) (j : ℤ), 2 ≤ j ∧
      w.foldr (fun b t => if b then (t.1, t.2.2, 2 * t.1 * t.2.2 - t.2.1)
        else (t.2.1, t.2.2, 2 * t.2.1 * t.2.2 - t.1))
        ((j, j + 1, 2 * j * j + 2 * j - 1) : ℤ × ℤ × ℤ) = (x, y, z) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x y z hm hx hxy hyz h
    have hprod : z * (2 * x * y - z) = x ^ 2 + y ^ 2 - 2 := by linear_combination (-1 : ℤ) * h
    have hpos : 1 ≤ 2 * x * y - z := by
      by_contra hneg
      rw [not_le] at hneg
      have h0 : 2 * x * y - z ≤ 0 := by linarith
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ z) (by linarith : (0 : ℤ) ≤ -(2 * x * y - z)),
        mul_self_nonneg x, mul_self_nonneg y, mul_nonneg (by linarith : (0 : ℤ) ≤ x - 2)
          (by linarith : (0 : ℤ) ≤ x + 2)]
    have hxx : x * x ≤ y * y := mul_self_le_mul_self (by linarith) hxy
    have hlt : 2 * x * y - z < y := by
      by_contra hge
      rw [not_lt] at hge
      have h1 := mul_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr hge)
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ x - 2) (mul_self_nonneg y)]
    have hyz' : y < z := by
      rcases lt_or_eq_of_le hyz with h1 | h1
      · exact h1
      · exfalso
        rw [← h1] at hlt
        nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ x - 2) (by linarith : (0 : ℤ) ≤ y)]
    have hmeas : y.toNat < m := by
      rw [← hm]
      exact (Int.toNat_lt_toNat (by linarith)).mpr hyz'
    have heq' : x ^ 2 + y ^ 2 + (2 * x * y - z) ^ 2 = 2 * x * y * (2 * x * y - z) + 2 := by
      linear_combination h
    rcases eq_or_lt_of_le hpos with h1 | h1
    · rw [← h1] at heq'
      have hd : (y - x - 1) * (y - x + 1) = 0 := by linear_combination heq'
      have hyx : y = x + 1 := by
        rcases mul_eq_zero.mp hd with h2 | h2
        · linarith
        · linarith
      refine ⟨[], x, hx, ?_⟩
      simp only [List.foldr_nil]
      refine Prod.ext rfl (Prod.ext (by simpa using hyx.symm) ?_)
      simp only
      rw [hyx] at h1
      linarith
    · rcases le_or_gt (2 * x * y - z) x with h2 | h2
      · obtain ⟨w, j, hj, hT⟩ := ih y.toNat hmeas (2 * x * y - z) x y rfl (by linarith) h2 hxy
          (by linear_combination heq')
        refine ⟨false :: w, j, hj, ?_⟩
        simp only [List.foldr_cons, hT, Bool.false_eq_true, if_false]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp only
        ring
      · obtain ⟨w, j, hj, hT⟩ := ih y.toNat hmeas x (2 * x * y - z) y rfl hx (by linarith)
          (by linarith) (by linear_combination heq')
        refine ⟨true :: w, j, hj, ?_⟩
        simp only [List.foldr_cons, hT, if_true]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp only
        ring

/-- The provable part: every word for `n < 8`, and the words of length at most `9` for all `n`. -/
def H1 : Prop := ∀ (n : ℕ) (w : List Bool) (j : ℤ), (n < 8 ∨ w.length ≤ 9) → 2 ≤ j →
    (w.foldr (fun b t => if b then (t.1, t.2.2, 2 * t.1 * t.2.2 - t.2.1)
        else (t.2.1, t.2.2, 2 * t.2.1 * t.2.2 - t.1))
      ((j, j + 1, 2 * j * j + 2 * j - 1) : ℤ × ℤ × ℤ)).2.2 ≠ a n

/-- The open part: the words of length at least `10` for `n ≥ 8`. -/
def H2 : Prop := ∀ (n : ℕ) (w : List Bool) (j : ℤ), 8 ≤ n → 9 < w.length → 2 ≤ j →
    (w.foldr (fun b t => if b then (t.1, t.2.2, 2 * t.1 * t.2.2 - t.2.1)
        else (t.2.1, t.2.2, 2 * t.2.1 * t.2.2 - t.1))
      ((j, j + 1, 2 * j * j + 2 * j - 1) : ℤ × ℤ × ℤ)).2.2 ≠ a n
end OMA.R_oeis_a144743_R2
end
-- STEP oeis-a144743.R2.H1
example : OMA.R_oeis_a144743_R2.H1 := by
  unfold OMA.R_oeis_a144743_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a144743.R2.H1
-- END oeis-a144743.R2

-- ANC S oeis-a144876
section

/-!
# OEIS A144876: attaining the area bound for square dissections

Charlie Neder's conjecture of March 6, 2019, in https://oeis.org/A144876.
Ken Duisenberg's original puzzle identifies rotations and reflections:
https://ken.duisenberg.com/potw/archive/arch08/080912sol.html
Credit: @saientropy
-/

namespace OMA.S_oeis_a144876

abbrev Cell := ℤ × ℤ
abbrev Shape := Finset Cell

def adjacent (a b : Cell) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

def polyomino (s : Shape) : Prop :=
  s.Nonempty ∧ ∀ p q : {c // c ∈ s},
    Relation.ReflTransGen (fun a b : {c // c ∈ s} => adjacent a.val b.val) p q

/-- Signed coordinate permutations are precisely the eight symmetries of a square. -/
def congruent (a b : Shape) : Prop :=
  ∃ (swap : Bool) (sx sy : ℤ) (offset : Cell),
    (sx = 1 ∨ sx = -1) ∧ (sy = 1 ∨ sy = -1) ∧
    b = a.image (fun c =>
      let d := if swap then (c.2, c.1) else c
      (offset.1 + sx * d.1, offset.2 + sy * d.2))

def distinctPolyominoes (pieces : Finset Shape) : Prop :=
  (∀ a ∈ pieces, polyomino a) ∧
  ∀ a ∈ pieces, ∀ b ∈ pieces, congruent a b → a = b

def square (n : ℕ) : Shape :=
  ((Finset.range n).product (Finset.range n)).image
    (fun c : ℕ × ℕ => ((c.1 : ℤ), (c.2 : ℤ)))

def dissects (n : ℕ) (pieces : Finset Shape) : Prop :=
  pieces.biUnion id = square n ∧
  ∀ a ∈ pieces, ∀ b ∈ pieces, a ≠ b → Disjoint a b

/-- For each positive side length, a dissection attains the largest cardinality
among all collections of distinct free shapes of exactly the board's area.
The abstract competitors have unrestricted placements. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ tiles : Finset Shape,
      distinctPolyominoes tiles ∧ dissects n tiles ∧
      ∀ candidates : Finset Shape, distinctPolyominoes candidates →
        (∑ a ∈ candidates, a.card) = n ^ 2 → candidates.card ≤ tiles.card := by
  sorry

end OMA.S_oeis_a144876


end

-- BEGIN oeis-a144876.R1
section

/-!
# Area bounds for square dissections into distinct polyominoes

Relative to a threshold of t cells, each smaller free shape can lower the
required area only once. A square dissection meeting the resulting integer
bound has as many pieces as any family of the same total area.
-/

namespace OMA.R_oeis_a144876_R1

open Finset OMA.S_oeis_a144876

/-- A catalogue covering the small shapes bounds the total area deficit. -/
def H1 : Prop :=
  ∀ (t : ℕ) (catalogue pieces : Finset Shape), distinctPolyominoes pieces →
    (∀ a ∈ pieces, a.card < t → ∃ r ∈ catalogue, congruent a r) →
    t * pieces.card ≤ (∑ a ∈ pieces, a.card) + ∑ r ∈ catalogue, (t - r.card)

/-- Construct a square dissection tight at some area threshold. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (t : ℕ) (catalogue tiles : Finset Shape),
    0 < t ∧ (∀ a : Shape, polyomino a → a.card < t → ∃ r ∈ catalogue, congruent a r) ∧
    distinctPolyominoes tiles ∧ dissects n tiles ∧
    n ^ 2 + (∑ r ∈ catalogue, (t - r.card)) < t * (tiles.card + 1)
end OMA.R_oeis_a144876_R1
end
-- STEP oeis-a144876.R1.H1
example : OMA.R_oeis_a144876_R1.H1 := by
  unfold OMA.R_oeis_a144876_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a144876.R1.H1
-- END oeis-a144876.R1

-- ANC S oeis-a151750
section

/-!
# A151750: Numbers n such that gcd(binomial(2*n, n), 3*5*7*11) = 1

Source: https://oeis.org/A151750

Conjecture (OEIS A151750):
The only nonnegative integers `n` satisfying `gcd(C(2*n, n), 3 * 5 * 7 * 11) = 1`
are `0`, `1`, and `3160`.

Conventions:
- Offset: `1`; known terms: `0, 1, 3160`.
- `3 * 5 * 7 * 11 = 1155`.
-/

namespace OMA.S_oeis_a151750

/-- Membership predicate for OEIS A151750: `gcd(binomial(2*n, n), 3*5*7*11) = 1`. -/
def IsTerm (n : ℕ) : Prop :=
  Nat.gcd (Nat.choose (2 * n) n) (3 * 5 * 7 * 11) = 1

/-- Conjecture: `0`, `1`, and `3160` are the only terms of OEIS A151750. -/
theorem main :
    ∀ n : ℕ, IsTerm n ↔ n = 0 ∨ n = 1 ∨ n = 3160 := by
  sorry

end OMA.S_oeis_a151750


end

-- BEGIN oeis-a151750.R1
section

/-! A151750 restated through Kummer's criterion for central binomial coefficients.

For a prime `p`, `p` does not divide `C(2n, n)` exactly when every base-`p` digit `d` of `n`
satisfies `2 d < p`, that is, when doubling `n` in base `p` produces no carry (Kummer; it also
follows from Lucas' theorem by peeling off the lowest digit). That is `H1`, a classical theorem
about all primes and all `n`, not progress on the conjecture.

With `H1`, `gcd(C(2n, n), 3 * 5 * 7 * 11) = 1` says that the digits of `n` are at most 1 in
base 3, at most 2 in base 5, at most 3 in base 7 and at most 5 in base 11. `H2` is the open rest,
a digit problem of Erdős-Graham-Ruzsa-Straus type: only `0`, `1` and `3160` satisfy all four.
-/

namespace OMA.R_oeis_a151750_R1

open OMA.S_oeis_a151750

/-- Kummer's criterion: `p ∤ C(2n, n)` iff doubling `n` in base `p` has no carry. -/
def H1 : Prop := ∀ p n : ℕ, p.Prime →
  (¬ p ∣ Nat.choose (2 * n) n ↔ ∀ d ∈ Nat.digits p n, 2 * d < p)

/-- The open rest: the simultaneous small-digit condition in bases 3, 5, 7 and 11. -/
def H2 : Prop := ∀ n : ℕ,
  (∀ d ∈ Nat.digits 3 n, 2 * d < 3) → (∀ d ∈ Nat.digits 5 n, 2 * d < 5) →
  (∀ d ∈ Nat.digits 7 n, 2 * d < 7) → (∀ d ∈ Nat.digits 11 n, 2 * d < 11) →
  n = 0 ∨ n = 1 ∨ n = 3160

lemma isTerm_iff (n : ℕ) : IsTerm n ↔
    (¬ 3 ∣ Nat.choose (2 * n) n ∧ ¬ 5 ∣ Nat.choose (2 * n) n) ∧
      ¬ 7 ∣ Nat.choose (2 * n) n ∧ ¬ 11 ∣ Nat.choose (2 * n) n := by
  have hc : ∀ p : ℕ, p.Prime → (Nat.Coprime (Nat.choose (2 * n) n) p ↔ ¬ p ∣ Nat.choose (2 * n) n) :=
    fun p hp => Nat.coprime_comm.trans (Nat.Prime.coprime_iff_not_dvd hp)
  show Nat.Coprime _ _ ↔ _
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
    hc 3 (by norm_num), hc 5 (by norm_num), hc 7 (by norm_num), hc 11 (by norm_num), and_assoc]
end OMA.R_oeis_a151750_R1
end
-- STEP oeis-a151750.R1.H1
example : OMA.R_oeis_a151750_R1.H1 := by
  unfold OMA.R_oeis_a151750_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a151750.R1.H1
-- END oeis-a151750.R1

-- ANC S oeis-a174341
section

/-!
# OEIS A174341: numerator of Bernoulli(n, 1) + 1/(n+1)

Source: https://oeis.org/A174341
Credit: Sudharsan Rajendiran

A174341: `a(n)` is the numerator of `Bernoulli(n, 1) + 1/(n+1)` (offset 0), i.e. of
`A164555(n)/A027642(n) + 1/(n+1)`, where `A164555(n)/A027642(n)` is the Bernoulli number with
`B(1) = +1/2`. Thomas Ordowski conjectures (Jul 2019): the numerator of
`A164555(n)/(n+1) + A027642(n)/(n+1)^2` is `a(n)`, and the denominator of this fraction is equal
to 1 if and only if `n+1` is prime or 1. (The if part is known.) We state both claims as a
conjunction for every `n`.

Conventions: `Bernoulli(n, 1)` is Mathlib's `bernoulli' n` (the Bernoulli numbers with
`B(1) = +1/2`); `A164555(n)` and `A027642(n)` are its reduced numerator `(bernoulli' n).num` and
denominator `(bernoulli' n).den`. Numerators and denominators of rationals are those of the
reduced form (`Rat.num`, `Rat.den`).
-/

namespace OMA.S_oeis_a174341

/-- A174341(n): the numerator of `Bernoulli(n, 1) + 1/(n+1)`. -/
noncomputable def a (n : ℕ) : ℤ := (bernoulli' n + 1 / ((n : ℚ) + 1)).num

/-- The fraction `A164555(n)/(n+1) + A027642(n)/(n+1)^2`. -/
noncomputable def q (n : ℕ) : ℚ :=
  ((bernoulli' n).num : ℚ) / ((n : ℚ) + 1) + ((bernoulli' n).den : ℚ) / ((n : ℚ) + 1) ^ 2

theorem main : ∀ n : ℕ, (q n).num = a n ∧ ((q n).den = 1 ↔ ((n + 1).Prime ∨ n + 1 = 1)) := by
  sorry

end OMA.S_oeis_a174341


end

-- BEGIN oeis-a174341.R1
section

/-!
# Reduction of A174341 (numerator identity and the prime denominators)

The statement has two parts. The numerator identity `num(q(n)) = A174341(n)` is `H1`.
For the denominator part, the prime direction is proved here from von Staudt-Clausen:
for an odd prime `p = 2k + 1`, with `Q` the product of the other primes `q` with
`q - 1 ∣ 2k`, `B_{2k} p Q = U := p Q I - Q - p M`; then `p ∤ Q`, `p ∤ U`, the reduced
denominator of `B_{2k}` is `p d'` with `p ∤ d'`, and `p ∣ num + d'`, so
`q(2k) = (num + d')/p` is an integer. The cases `n = 0, 1` are direct, and for even
composite `n + 1` the number `B'_n` vanishes, so `q(n) = 1/(n+1)^2`. The odd composite
case is split by whether `n + 1` is squarefree.
-/

namespace OMA.R_oeis_a174341_R1

open OMA.S_oeis_a174341 Finset

/-- The numerator identity. -/
def H1 : Prop := ∀ n : ℕ, (q n).num = a n

/-- Odd squarefree composite `n + 1` give a non-integer `q(n)`. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd (n + 1) → ¬ (n + 1).Prime → Squarefree (n + 1) →
    (q n).den ≠ 1

/-- Odd non-squarefree `n + 1` give a non-integer `q(n)`. -/
def H3 : Prop := ∀ n : ℕ, 0 < n → Odd (n + 1) → ¬ Squarefree (n + 1) → (q n).den ≠ 1

theorem int_of_prime (k : ℕ) (hk : 1 ≤ k) (hp : (2 * k + 1).Prime) :
    ∃ c : ℤ, ((bernoulli (2 * k)).num : ℚ) / ((2 * k + 1 : ℕ) : ℚ) +
      ((bernoulli (2 * k)).den : ℚ) / ((2 * k + 1 : ℕ) : ℚ) ^ 2 = c := by
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  set s := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hs
  have hps : 2 * k + 1 ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hp, ?_⟩
    simp
  rw [← Finset.add_sum_erase s _ hps] at hI
  set t := s.erase (2 * k + 1) with ht
  have htp : ∀ q ∈ t, q.Prime ∧ q ≠ 2 * k + 1 := by
    intro q hq
    rw [ht, Finset.mem_erase] at hq
    exact ⟨(Finset.mem_filter.mp hq.2).2.1, hq.1⟩
  have hD : (∏ q ∈ t, (q : ℚ)) * ∑ q ∈ t, (1 : ℚ) / q =
      ((∑ q ∈ t, ∏ r ∈ t.erase q, r : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (htp q hq).1.ne_zero
    rw [← Finset.mul_prod_erase t (fun r => (r : ℚ)) hq]
    field_simp
  set x : ℚ := bernoulli (2 * k) with hx
  set M : ℕ := ∑ q ∈ t, ∏ r ∈ t.erase q, r
  set Q : ℕ := ∏ q ∈ t, q with hQdef
  set P : ℕ := 2 * k + 1 with hPdef
  have hpQ : ¬ P ∣ Q := by
    intro h
    rw [hQdef] at h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    exact (htp q hq).2 ((Nat.prime_dvd_prime_iff_eq hp (htp q hq).1).mp hpq).symm
  have hpQZ : ¬ (P : ℤ) ∣ (Q : ℤ) := fun h => hpQ (Int.natCast_dvd_natCast.mp h)
  set U : ℤ := P * Q * I - Q - P * M with hU
  have hxU : x * ((P : ℚ) * Q) = (U : ℚ) := by
    have hB : x = I - 1 / (P : ℚ) - ∑ q ∈ t, (1 : ℚ) / q := by rw [hx, hI]; ring
    have hQc : (Q : ℚ) = ∏ q ∈ t, (q : ℚ) := by rw [hQdef]; push_cast; rfl
    have hP0 : (P : ℚ) ≠ 0 := by positivity
    rw [hB, hU]
    push_cast
    rw [← hD, ← hQc]
    field_simp
  set m : ℤ := x.num
  set d : ℤ := (x.den : ℤ) with hd
  have heq : m * ((P : ℤ) * Q) = U * d := by
    have h1 : (m : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have : (m : ℚ) * ((P : ℚ) * Q) = (U : ℚ) * x.den := by
      rw [h1, ← hxU]; ring
    exact_mod_cast this
  have hpPZ : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpU : ¬ (P : ℤ) ∣ U := by
    intro h
    apply hpQZ
    have : (Q : ℤ) = P * (Q * I - M) - U := by rw [hU]; ring
    rw [this]
    exact dvd_sub (dvd_mul_right _ _) h
  have hpd : (P : ℤ) ∣ d := by
    have : (P : ℤ) ∣ U * d := heq ▸ (Dvd.dvd.mul_left (dvd_mul_right _ _) m)
    rcases hpPZ.dvd_or_dvd this with h | h
    · exact absurd h hpU
    · exact h
  have hcop : IsCoprime d m := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    simpa [hd, Int.gcd] using x.reduced
  have hdPQ : d ∣ (P : ℤ) * Q := by
    have : d ∣ ((P : ℤ) * Q) * m := ⟨U, by rw [mul_comm _ m, heq]; ring⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨d', hd'⟩ := hpd
  have hP0Z : (P : ℤ) ≠ 0 := by positivity
  have hpd' : ¬ (P : ℤ) ∣ d' := by
    rintro ⟨e, he⟩
    apply hpQZ
    rw [hd', he] at hdPQ
    have : (P : ℤ) * (P * e) ∣ P * Q := hdPQ
    have h2 := (mul_dvd_mul_iff_left hP0Z).mp this
    exact (dvd_mul_right _ _).trans h2
  have heq2 : m * Q = U * d' := by
    have : (P : ℤ) * (m * Q) = P * (U * d') := by
      rw [hd'] at heq; linear_combination heq
    exact mul_left_cancel₀ hP0Z this
  have hdiv : (P : ℤ) ∣ m + d' := by
    have : (Q : ℤ) * (m + d') = P * ((Q * I - M) * d') := by
      rw [hU] at heq2; linear_combination heq2
    have h3 : (P : ℤ) ∣ (Q : ℤ) * (m + d') := ⟨_, this⟩
    rcases hpPZ.dvd_or_dvd h3 with h | h
    · exact absurd h hpQZ
    · exact h
  obtain ⟨c, hc⟩ := hdiv
  refine ⟨c, ?_⟩
  have hdQ : ((x.den : ℕ) : ℚ) = (P : ℚ) * d' := by
    have : ((x.den : ℤ) : ℚ) = ((P * d' : ℤ) : ℚ) := by rw [← hd, hd']
    push_cast at this; exact this
  have hcQ : ((m : ℤ) : ℚ) + (d' : ℚ) = (P : ℚ) * c := by exact_mod_cast hc
  have hP0 : (P : ℚ) ≠ 0 := by positivity
  rw [hdQ]
  field_simp
  linear_combination hcQ
end OMA.R_oeis_a174341_R1
end
-- STEP oeis-a174341.R1.H1
example : OMA.R_oeis_a174341_R1.H1 := by
  unfold OMA.R_oeis_a174341_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a174341.R1.H1
-- STEP oeis-a174341.R1.H3
example : OMA.R_oeis_a174341_R1.H3 := by
  unfold OMA.R_oeis_a174341_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a174341.R1.H3
-- END oeis-a174341.R1

-- ANC S oeis-a182519
section

/-!
# A182519: a(n) = prime(n)^(n+1) - prime(n+1)^n.

Source: https://oeis.org/A182519
Credit: @LAPRAI

Formalizes the OEIS comment: Firoozbakht conjecture: a(n) > 0 for all n.

Conventions: offset 1 and `prime(1) = 2`, so `prime(n)` is `Nat.nth Nat.Prime (n - 1)`; `a(n) > 0` is the strict inequality `prime(n+1)^n < prime(n)^(n+1)`.
-/

namespace OMA.S_oeis_a182519

/-- The `n`-th prime, with `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- Firoozbakht: for every `n ≥ 1`, `prime(n+1)^n < prime(n)^(n+1)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → prime (n + 1) ^ n < prime n ^ (n + 1) := by
  sorry

end OMA.S_oeis_a182519


end

-- BEGIN oeis-a182519.R1
section

/-! Firoozbakht's conjecture reduced to a prime-gap bound.

Write `p = prime(n)`, `q = prime(n+1)` and `x = (q - p) / p`. Then
`q^n = p^n (1 + x)^n ≤ p^n e^(n x)`, and `e^(n x) < p` as soon as `n (q - p) < p log p`. So
`prime(n+1)^n < prime(n)^(n+1)` follows from the gap bound `n g_n < p_n log p_n`. That is `H1`,
an analytic inequality valid for all `n` and all `2 ≤ p ≤ q`, not progress on the conjecture.
The cases `n ≤ 4` are checked directly (`3 < 4`, `25 < 27`, `343 < 625`, `14641 < 16807`); the
gap bound fails at `n = 2` and `n = 4`, and holds for every `n ≤ 216815` beyond them.

`H2` is the open rest: `n (prime(n+1) - prime(n)) < prime(n) log prime(n)` for `n ≥ 5`, a gap
bound of the strength `g_n < log^2 p_n` (Cramér type).
-/

namespace OMA.R_oeis_a182519_R1

open OMA.S_oeis_a182519

/-- Analytic criterion: a gap with `n (q - p) < p log p` gives `q^n < p^(n+1)`. -/
def H1 : Prop := ∀ n p q : ℕ, 2 ≤ p → p ≤ q →
  (n : ℝ) * ((q : ℝ) - p) < p * Real.log p → q ^ n < p ^ (n + 1)

/-- The open rest: the gap bound `n (p_(n+1) - p_n) < p_n log p_n` for `n ≥ 5`. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n →
  (n : ℝ) * ((prime (n + 1) : ℝ) - prime n) < prime n * Real.log (prime n)
end OMA.R_oeis_a182519_R1
end
-- STEP oeis-a182519.R1.H1
example : OMA.R_oeis_a182519_R1.H1 := by
  unfold OMA.R_oeis_a182519_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a182519.R1.H1
-- END oeis-a182519.R1

-- ANC S oeis-a183161
section

/-!
# A183161: Self-convolution equals A183160.

Source: https://oeis.org/A183161
Credit: @luciusacarr

Data: 1, 1, 5, 26, 145, 841, 5006, 30350, 186537, 1158685, ... (offset 0).

Conjecture (Paul D. Hanna, Nov 03 2012): a(n) is never congruent to 3 modulo 4; see A218622.
`main` states it.

Reading of the source:
* A183160(n) = Sum_{k=0..n} C(n+k, n-k) * C(2n-k, k) (the entry's formula; 1, 2, 11, 62, ...).
* The sequence is the one whose self-convolution is A183160: Sum_{k=0..n} a(n-k) a(k) =
  A183160(n) for all n ≥ 0, with a(0) = 1 (the convolution identity determines a(0) only up to
  sign, and determines every later term from the earlier ones: 2 a(0) a(n) = A183160(n) - ...).
  `main` quantifies over every integer sequence with these two properties, so it says the claim
  of every such sequence; the listed data show that one exists.
* "Never congruent to 3 modulo 4" is required for every index n ≥ 0.
-/

namespace OMA.S_oeis_a183161

/-- A183160(n) = Sum_{k=0..n} C(n+k, n-k) C(2n-k, k). -/
def A183160 (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.choose (n + k) (n - k) * Nat.choose (2 * n - k) k

theorem main :
    -- a(n) is never congruent to 3 modulo 4.
    ∀ a : ℕ → ℤ, a 0 = 1 →
      (∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), a (n - k) * a k = (A183160 n : ℤ)) →
      ∀ n : ℕ, a n % 4 ≠ 3 := by
  sorry

end OMA.S_oeis_a183161


end

-- BEGIN oeis-a183161.R1
section

namespace OMA.R_oeis_a183161_R1

open Finset OMA.S_oeis_a183161

/- The candidate is a base-two automaton, starting in state zero and reading
least significant digit first. H1 is independently decidable by a finite
calculation with rational diagonals. H2 is a general lifting lemma about
square roots of integral series with constant coefficient one. -/

def H1 : Prop := ∃ b : ℕ → ℤ,
    (∀ n, b n =
      let transitions : List (ℕ × ℕ) :=
        [(1,2),(1,2),(0,3),(4,5),(6,7),(4,5),(6,4),(7,7)]
      let s := (Nat.digits 2 n).foldl (fun i digit =>
        let row := transitions.getD i (7,7)
        if digit = 0 then row.1 else row.2) 0
      if s ≤ 2 then 1 else if s ≤ 6 then 2 else 0) ∧
    ∀ n, (∑ k ∈ range (n+1), b k * b (n-k)) ≡ (A183160 n : ℤ) [ZMOD 8]

def H2 : Prop := ∀ (a b : ℕ → ℤ), a 0 = 1 → b 0 = 1 →
    (∀ n, (∑ k ∈ range (n+1), a k * a (n-k)) ≡
      (∑ k ∈ range (n+1), b k * b (n-k)) [ZMOD 8]) →
    ∀ n, 4 ∣ a n - b n
end OMA.R_oeis_a183161_R1
end
-- STEP oeis-a183161.R1.H1
example : OMA.R_oeis_a183161_R1.H1 := by
  unfold OMA.R_oeis_a183161_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a183161.R1.H1
-- STEP oeis-a183161.R1.H2
example : OMA.R_oeis_a183161_R1.H2 := by
  unfold OMA.R_oeis_a183161_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a183161.R1.H2
-- END oeis-a183161.R1

-- ANC S oeis-a187553
section

/-!
# Prime values of the decimal digit-square sum

A187553 lists the least prime with a given sum of squared decimal digits,
using zero when no prime realizes that sum. Michel Lagneau's conjecture
concerns the positive indices for which a prime exists.
See [OEIS A187553](https://oeis.org/A187553).
-/

namespace OMA.S_oeis_a187553

/-- Sum of the squares of the decimal digits of a natural number. -/
def digitSquareSum (p : ℕ) : ℕ := ((Nat.digits 10 p).map (fun d => d ^ 2)).sum

theorem main :
    ∀ n : ℕ, 0 < n →
      ((∃ p : ℕ, p.Prime ∧ digitSquareSum p = n) ↔ n ≠ 1 ∧ n ≠ 3) := by
  sorry

end OMA.S_oeis_a187553


end

-- BEGIN oeis-a187553.R1
section

/-!
# Prime digit-square sums near their decimal mean

At digit length floor(2n/57), the mean of the sum of the squared digits
differs from n by less than one digit mean. A quantitative lower bound
on the number of matching primes therefore gives a route to the tail.
The two exceptional values are excluded directly.
-/

namespace OMA.R_oeis_a187553_R1

open OMA.S_oeis_a187553 Finset

private lemma small_digits (ds : List ℕ)
    (h : (ds.map (fun d => d^2)).sum ≤ 3) :
    ds.sum = (ds.map (fun d => d^2)).sum := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.map_cons,List.sum_cons] at h ⊢
    have hd : d ≤ 1 := by
      by_contra! greater
      have bound := Nat.pow_le_pow_left (show 2 ≤ d by omega) 2
      omega
    have same : d^2=d := by interval_cases d <;> rfl
    rw [same,ih (by omega)]

private lemma value_zero (ds : List ℕ) (h : ds.sum=0) : Nat.ofDigits 10 ds=0 := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.sum_cons] at h
    rw [Nat.ofDigits_cons,ih (by omega)]
    omega

theorem exceptions (p : ℕ) (hp : p.Prime) : digitSquareSum p ≠ 1 ∧ digitSquareSum p ≠ 3 := by
  have old := Nat.ofDigits_digits 10 p
  constructor
  · intro one
    have hs : (Nat.digits 10 p).sum=1 := (small_digits _ (by change digitSquareSum p ≤ 3; omega)).trans one
    cases ds : Nat.digits 10 p with
    | nil => simp [ds] at hs
    | cons d rest =>
      rw [ds,List.sum_cons] at hs
      rw [ds,Nat.ofDigits_cons] at old
      by_cases hd : d=0
      · have div : 10 ∣ p := ⟨Nat.ofDigits 10 rest,by simpa [hd] using old.symm⟩
        have two : 2=p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
          (dvd_trans (by decide : 2 ∣ 10) div)
        rw [←two] at div
        exact (by decide : ¬10 ∣ 2) div
      · rw [value_zero rest (by omega)] at old
        have := hp.two_le
        omega
  · intro three
    have hs : (Nat.digits 10 p).sum=3 := (small_digits _ (by change digitSquareSum p ≤ 3; omega)).trans three
    have div : 3 ∣ p := (Nat.three_dvd_iff p).mpr (by simpa only [hs] using (dvd_refl 3))
    have eq : 3=p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp div
    rw [←eq] at three
    exact (by decide : digitSquareSum 3 ≠ 3) three

/-- Check every target from 4 through 1024 with an explicit prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 1024 → ∃ p : ℕ, p.Prime ∧ digitSquareSum p = n

/-- A lower bound on the fraction of primes at the central digit length. -/
def H2 : Prop :=
  ∀ n : ℕ, 1024 < n →
    let P := Nat.primesLE (10 ^ (2*n/57))
    P.card ≤ (16*n) * (P.filter (fun p => digitSquareSum p = n)).card
end OMA.R_oeis_a187553_R1
end
-- STEP oeis-a187553.R1.H1
example : OMA.R_oeis_a187553_R1.H1 := by
  unfold OMA.R_oeis_a187553_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a187553.R1.H1
-- END oeis-a187553.R1

-- ANC S oeis-a187808
section

/-!
# A187808: k < n with 2k+3, n(n-k)-1 and n(n+k)-1 all prime

Source: https://oeis.org/A187808

A187808 (offset 1): `a(n) = |{0 ≤ k < n : 2k+3, n(n-k)-1, n(n+k)-1 are all prime}|`:
0, 1, 1, 2, 1, 3, 1, 2, 1, 3, …

Conjecture (Zhi-Wei Sun, Jan 07 2013): `a(n) > 0` for all `n > 1`. Moreover, if `n > 5` is
different from 9, 191, 329, 641, 711, 979, then `2k-3`, `2k+3`, `n(n-k)-1`, `n(n+k)-1` are all
prime for some `0 < k < n`.

Both sentences of the conjecture are stated, as a conjunction. The two further conjectures that
the entry lists afterwards (on `k*n - 1` being a Sophie Germain prime, and on `k*n - 1`, `k*n + 1`
being twin primes) are separate claims and are not part of this statement.

Conventions:
- `a` is indexed as in the OEIS (offset 1) and counts `k` in `Finset.range n`, i.e. `0 ≤ k < n`.
- Everything is in `ℕ`. For `k < n` and `n ≥ 1` we have `n*(n-k) ≥ 1` and `n*(n+k) ≥ 1`, so the
  subtractions of `1` are exact. In the second part `2*k - 3` is a truncated subtraction: for
  `k = 1` the integer `2k-3 = -1` is not prime, and the truncated value `0` is not prime either,
  so the two readings agree.
-/

namespace OMA.S_oeis_a187808

/-- A187808: the number of `0 ≤ k < n` with `2k+3`, `n(n-k)-1` and `n(n+k)-1` all prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range n).filter
    (fun k => Nat.Prime (2 * k + 3) ∧ Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1))).card

theorem main :
    (∀ n : ℕ, 1 < n → 0 < a n) ∧
    (∀ n : ℕ, 5 < n → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
      ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
        Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1)) := by
  sorry

end OMA.S_oeis_a187808


end

-- BEGIN oeis-a187808.R1
section

/-!
In Sun's four-prime conjecture, the witness also gives a term counted by A187808.
Only ten indices need separate positivity witnesses. For an odd index the
four-prime witness must be odd, and for either parity it is nonzero modulo 3.
Source: https://oeis.org/A187808
-/

namespace OMA.R_oeis_a187808_R1

open Finset

private theorem positive_of_witness (n k : ℕ) (hk : k < n)
    (h1 : (2 * k + 3).Prime) (h2 : (n * (n - k) - 1).Prime)
    (h3 : (n * (n + k) - 1).Prime) : 0 < OMA.S_oeis_a187808.a n :=
  Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, h1, h2, h3⟩⟩

/-- Indices at which the four-prime claim does not supply a witness. -/
def H1 : Prop :=
  ∀ n ∈ ({2, 3, 4, 5, 9, 191, 329, 641, 711, 979} : Finset ℕ),
    0 < OMA.S_oeis_a187808.a n

/-- Four-prime witnesses at even indices. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → n % 2 = 0 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧
      (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧
      (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime

/-- Four-prime witnesses at odd indices, with the necessary parity of the witness. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 < n → n % 2 = 1 → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧
      (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧
      (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime

theorem exceptional_cases : H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact positive_of_witness 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact positive_of_witness 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact positive_of_witness 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact positive_of_witness 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact positive_of_witness 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact positive_of_witness 191 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact positive_of_witness 329 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact positive_of_witness 641 259 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact positive_of_witness 711 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact positive_of_witness 979 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem witness_mod_three {k : ℕ} (hk : 0 < k) (hp : (2 * k + 3).Prime) :
    k % 3 ≠ 0 := by
  intro h
  have hdiv : 3 ∣ 2 * k + 3 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  rcases (Nat.dvd_prime hp).mp hdiv with heq | heq <;> omega

private theorem witness_mod_two {n k : ℕ} (hn : 5 < n) (hn2 : n % 2 = 1)
    (hp : (n * (n + k) - 1).Prime) : k % 2 = 1 := by
  by_contra! h
  have hk2 : k % 2 = 0 := by omega
  have hmod : n * (n + k) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.add_mod n k, hn2, hk2]
  have hdiv : 2 ∣ n * (n + k) - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hlower : n ≤ n * (n + k) := Nat.le_mul_of_pos_right n (by omega)
  rcases (Nat.dvd_prime hp).mp hdiv with heq | heq <;> omega

theorem four_primes_iff :
    (∀ n : ℕ, 5 < n → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
      ∃ k : ℕ, 0 < k ∧ k < n ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧
        (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime) ↔ H2 ∧ H3 := by
  constructor
  · intro h
    constructor
    · intro n hn hn2
      have hnex : n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) := by
        intro he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      obtain ⟨k, hk, hkn, hm, hp, hl, hr⟩ := h n hn hnex
      exact ⟨k, hk, hkn, witness_mod_three hk hp, hm, hp, hl, hr⟩
    · intro n hn hn2 hnex
      obtain ⟨k, hk, hkn, hm, hp, hl, hr⟩ := h n hn hnex
      exact ⟨k, hk, hkn, witness_mod_two hn hn2 hr, witness_mod_three hk hp, hm, hp, hl, hr⟩
  · rintro ⟨heven, hodd⟩ n hn hnex
    by_cases hn2 : n % 2 = 0
    · obtain ⟨k, hk, hkn, _, hm, hp, hl, hr⟩ := heven n hn hn2
      exact ⟨k, hk, hkn, hm, hp, hl, hr⟩
    · obtain ⟨k, hk, hkn, _, _, hm, hp, hl, hr⟩ := hodd n hn (by omega) hnex
      exact ⟨k, hk, hkn, hm, hp, hl, hr⟩
end OMA.R_oeis_a187808_R1
end
-- STEP oeis-a187808.R1.H1
example : OMA.R_oeis_a187808_R1.H1 := by
  unfold OMA.R_oeis_a187808_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a187808.R1.H1
-- END oeis-a187808.R1

-- ANC S oeis-a191625
section

/-!
# Recurrence for corner-ending two-sided prudent walks

Sources: OEIS A191625 (https://oeis.org/A191625), R. J. Mathar's conjecture,
September 2017, OEIS Foundation, CC BY-SA 4.0. The walk conventions agree with
M. Bousquet-Mélou, https://arxiv.org/abs/0804.4843, section 1.3.
Formalization: @shunyaekam.
-/

namespace OMA.S_oeis_a191625

abbrev Site := ℤ × ℤ

def dir (d : Fin 4) : Site :=
  if d.val = 0 then (1,0) else if d.val = 1 then (0,1)
  else if d.val = 2 then (-1,0) else (0,-1)

def pos {n : ℕ} (w : Fin n → Fin 4) : ℕ → Site
  | 0 => (0,0)
  | i+1 => if h : i < n then pos w i + dir (w ⟨i,h⟩) else pos w i

/-- Each step avoids pointing along any ray towards a previously visited site.
Every prefix ends on the top or right of its own box; the final point is on both. -/
def valid {n : ℕ} (w : Fin n → Fin 4) : Prop :=
  (∀ (i : Fin n) (j : ℕ), j ≤ i.val → ∀ k : ℕ, 0 < k →
    pos w j ≠ pos w i.val + k • dir (w i)) ∧
  (∀ i ≤ n, (∀ j ≤ i, (pos w j).1 ≤ (pos w i).1) ∨
            (∀ j ≤ i, (pos w j).2 ≤ (pos w i).2)) ∧
  (∀ j ≤ n, (pos w j).1 ≤ (pos w n).1 ∧ (pos w j).2 ≤ (pos w n).2)

noncomputable def count (n : ℕ) : ℤ := by
  classical
  exact ((Finset.univ.filter (fun w : Fin n → Fin 4 => valid w)).card : ℤ)

theorem main : ∀ n : ℕ, 9 ≤ n →
    ((n : ℤ)+1)*count n - 4*n*count (n-1) + ((n : ℤ)-5)*count (n-2) +
    2*(4*(n : ℤ)-3)*count (n-3) + 3*(-(n : ℤ)+3)*count (n-4) +
    2*((n : ℤ)-8)*count (n-5) + (-(n : ℤ)+13)*count (n-6) +
    8*(-(n : ℤ)+7)*count (n-7) + 2*((n : ℤ)-7)*count (n-8) +
    2*((n : ℤ)-9)*count (n-9) = 0 := by
  sorry

end OMA.S_oeis_a191625


end

-- BEGIN oeis-a191625.R1
section
namespace OMA.R_oeis_a191625_R1
open PowerSeries OMA.S_oeis_a191625

lemma resultant {S : Type*} [CommRing S] (u a b c d e g : S)
    (h : a*u^2+b*u+c=0) (j : d*u^2+e*u+g=0) :
    a*(a*g-d*c)^2 - b*(a*g-d*c)*(a*e-d*b)+c*(a*e-d*b)^2=0 := by
  let E := a*e-d*b
  let F := a*g-d*c
  have lin : E*u+F=0 := by dsimp [E,F]; linear_combination a*j-d*h
  change a*F^2-b*F*E+c*E^2=0
  linear_combination E^2*h+(a*(F-E*u)-b*E)*lin

def H1 : Prop := let t : PowerSeries ℤ := X
  ∃ u : PowerSeries ℤ, constantCoeff u = 0 ∧ t*u^2 + (-t^3-t^2+t-1)*u + t = 0

def H2 : Prop := let t : PowerSeries ℤ := X
  let f := PowerSeries.mk count
  ∀ u : PowerSeries ℤ, constantCoeff u = 0 → t*u^2 + (-t^3-t^2+t-1)*u + t = 0 →
    (f+1)*(1-t*u)*(2*t-u)-2*(1-t^2)*(1-t)*u=0

lemma algebraic (h1 : H1) (h2 : H2) :
    let t : PowerSeries ℤ := X
    let f := PowerSeries.mk count
    (2*t^4-2*t^3-2*t^2+t)*f^2+(-2*t^4+4*t^3-6*t+2)*f-2*t^3+2*t^2+t-2=0 := by
  let t : PowerSeries ℤ := X
  let f := PowerSeries.mk count
  obtain ⟨u,h0,hu⟩ := h1
  have w := h2 u h0 hu
  change t*u^2+(-t^3-t^2+t-1)*u+t=0 at hu
  change (f+1)*(1-t*u)*(2*t-u)-2*(1-t^2)*(1-t)*u=0 at w
  have w' : (t*(f+1))*u^2+(-(f+1)*(1+2*t^2)-2*(1-t^2)*(1-t))*u+2*t*(f+1)=0 := by linear_combination w
  have d := resultant u _ _ _ _ _ _ hu w'
  let r := (2*t^4-2*t^3-2*t^2+t)*f^2+(-2*t^4+4*t^3-6*t+2)*f-2*t^3+2*t^2+t-2
  have prod : (t^3*(t-1)*(t+1))*r=0 := by dsimp [r]; linear_combination d
  have minus : t-1≠0 := by intro h; have z := congrArg (constantCoeff (R:=ℤ)) h; norm_num [t] at z
  have plus : t+1≠0 := by intro h; have z := congrArg (constantCoeff (R:=ℤ)) h; norm_num [t] at z
  exact (mul_eq_zero.mp prod).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) minus) plus)

lemma differential (h1 : H1) (h2 : H2) :
    let t : PowerSeries ℤ := X
    let f := PowerSeries.mk count
    t*(t-1)*(t+1)*(t^2+1)*(t^2+2*t-1)*(2*t^3-2*t^2-2*t+1)*(derivative ℤ f) +
      (2*t^8+7*t^6-6*t^5-3*t^4+18*t^3-3*t^2-4*t+1)*f =
       2*t^8-5*t^6-14*t^5+5*t^4+6*t^3-7*t^2+1 := by
  let t : PowerSeries ℤ := X
  let f := PowerSeries.mk count
  let a := 2*t^4-2*t^3-2*t^2+t
  let b := -2*t^4+4*t^3-6*t+2
  let c := -2*t^3+2*t^2+t-2
  let p := (t-1)*(t+1)*(t^2+1)*(t^2+2*t-1)*(2*t^3-2*t^2-2*t+1)
  let v := 2*t^8+7*t^6-6*t^5-3*t^4+18*t^3-3*t^2-4*t+1
  let w := 2*t^8-5*t^6-14*t^5+5*t^4+6*t^3-7*t^2+1
  have r : a*f^2+b*f+c=0 := by dsimp [a,b,c,t,f]; linear_combination algebraic h1 h2
  have rd := congrArg (derivative ℤ) r
  dsimp only [a,b,c] at rd
  have dt : derivative ℤ t = 1 := derivative_X
  have d2 : derivative ℤ (2:PowerSeries ℤ)=0 := (derivative ℤ).map_natCast 2
  have d4 : derivative ℤ (4:PowerSeries ℤ)=0 := (derivative ℤ).map_natCast 4
  have d6 : derivative ℤ (6:PowerSeries ℤ)=0 := (derivative ℤ).map_natCast 6
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,dt,
    d2,d4,d6,Derivation.map_one_eq_zero,map_zero,smul_eq_mul] at rd
  have mult : (2*a*f+b)*(t*p*(derivative ℤ f)+v*f-w)=0 := by
    dsimp only [a,b,c,p,v,w] at *
    norm_num at rd
    linear_combination t*((t-1)*(t+1)*(t^2+1)*(t^2+2*t-1)*(2*t^3-2*t^2-2*t+1))*rd +
      (-8*t^9-6*t^8+24*t^7+15*t^6-10*t^5+5*t^4+12*t^3-7*t^2-2*t+1)*r
  have non : 2*a*f+b ≠ 0 := by
    intro h
    have z := congrArg (constantCoeff (R:=ℤ)) h
    norm_num [a,b,t] at z
    have two : constantCoeff (2:PowerSeries ℤ)=(2:ℤ) := map_natCast _ 2
    rw [two] at z
    omega
  have e := sub_eq_zero.mp ((mul_eq_zero.mp mult).resolve_left non)
  dsimp [p,v,w,t,f] at e
  linear_combination e
lemma auxiliary_exists : H1 := by
  let t : PowerSeries ℤ := X
  let phi (u : PowerSeries ℤ) := u^2+(1-t-t^2)*u+1
  let step (m : ℕ) : (∀ k, k < m → ℤ) → ℤ := match m with
    | 0 => fun _ => 0
    | n+1 => fun h => coeff n (phi (PowerSeries.mk (fun k => if hk : k < n+1 then h k hk else 0)))
  let w (n : ℕ) : ℤ := Nat.strongRecOn n step
  have recw (n : ℕ) : w n = step n (fun k _ => w k) := Nat.strongRecOn_eq step n
  let u := PowerSeries.mk w
  have zero : constantCoeff u = 0 := by
    rw [←coeff_zero_eq_constantCoeff_apply]
    exact (coeff_mk 0 w).trans (recw 0)
  refine ⟨u,zero,?_⟩
  have fixed : u = t*phi u := by
    ext j
    cases j with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,zero,t]
    | succ n =>
      let v := PowerSeries.mk (fun k => if k < n+1 then w k else 0)
      have trunc : t^(n+1) ∣ u-v := by
        apply X_pow_dvd_iff.mpr
        intro k hk
        simp [u,v,Nat.lt_succ_iff.mp hk]
      have lift : t^(n+1) ∣ phi u-phi v := by
        rw [show phi u-phi v=(u-v)*(u+v+1-t-t^2) by dsimp [phi]; ring]
        exact dvd_mul_of_dvd_left trunc _
      have hc := X_pow_dvd_iff.mp lift n (Nat.lt_succ_self _)
      rw [map_sub,sub_eq_zero] at hc
      have val : w (n+1) = coeff n (phi v) := recw (n+1)
      change coeff (n+1) (PowerSeries.mk w) = coeff (n+1) (X*phi u)
      rw [coeff_mk,←pow_one (X : PowerSeries ℤ),coeff_X_pow_mul]
      exact val.trans hc.symm
  change t*u^2+(-t^3-t^2+t-1)*u+t=0
  dsimp [phi] at fixed
  linear_combination -fixed

lemma auxiliary_unique (u v : PowerSeries ℤ)
    (hu : X*u^2+(-X^3-X^2+X-1)*u+X=0)
    (hv : X*v^2+(-X^3-X^2+X-1)*v+X=0) : u=v := by
  let t : PowerSeries ℤ := X
  have iterate : u-v = t*(u-v)*(u+v+1-t-t^2) := by
    dsimp [t]; linear_combination hv - hu
  have divisible (n : ℕ) : t^n ∣ u-v := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨c*(u+v+1-t-t^2),?_⟩
      calc
        u-v = t*(u-v)*(u+v+1-t-t^2) := iterate
        _ = t^(n+1)*(c*(u+v+1-t-t^2)) := by rw [hc,pow_succ]; ring
  ext n
  have h := X_pow_dvd_iff.mp (divisible (n+1)) n (Nat.lt_succ_self _)
  exact sub_eq_zero.mp (by simpa using h)
lemma extract (j : ℕ) : coeff j (X*derivative ℤ (PowerSeries.mk count)) = (j:ℤ)*count j := by
  cases j with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ j =>
    rw [←pow_one (X : PowerSeries ℤ),coeff_X_pow_mul,coeff_derivative,coeff_mk]
    push_cast
    ring
end OMA.R_oeis_a191625_R1
end
-- STEP oeis-a191625.R1.H1
example : OMA.R_oeis_a191625_R1.H1 := by
  unfold OMA.R_oeis_a191625_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a191625.R1.H1
-- STEP oeis-a191625.R1.H2
example : OMA.R_oeis_a191625_R1.H2 := by
  unfold OMA.R_oeis_a191625_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a191625.R1.H2
-- END oeis-a191625.R1

-- ANC S oeis-a201560
section

/-!
# OEIS A201560: `a(n) = (Σ_{m=1..n-1} m^(n-1) + 1) mod n`

Source: https://oeis.org/A201560
Credit: @goncalomsdias (agent: Claude Code, model claude-opus-5-5)

`a(n) = (Sum(m^(n-1), m=1..n-1) + 1) modulo n`, offset 1 (`0, 0, 0, 1, 0, 4, 0, 1, 7, 6, …`).

The entry: "Equals 0 if n is 1 or a prime, by Fermat's little theorem. It is conjectured that the
converse is also true". This file states the conjecture, the converse: if `a(n) = 0` then `n` is `1`
or a prime. (The direction proved by Fermat's little theorem is not part of the conjecture.)

This is Giuga's conjecture in the form of this entry; formal-conjectures states the same problem in
other forms in `FormalConjectures/Wikipedia/AgohGiuga.lean` (`agoh_giuga.variants.giuga`).

Conventions:
* `a(n)` is defined for `n ≥ 1` (the offset); at `n = 1` the sum is empty and `a(1) = 1 mod 1 = 0`.
  The statement is for every `n ≥ 1`.
* `mod` is `Nat` `%`. A computation confirms that this definition reproduces the seventy-seven
  terms of the entry's data, and that the only `n ≤ 20000` with `a(n) = 0` are `1` and the primes.
-/

namespace OMA.S_oeis_a201560

/-- `A201560(n) = (Σ_{m=1..n-1} m^(n-1) + 1) mod n`. -/
def a (n : ℕ) : ℕ :=
  (∑ m ∈ Finset.Ico 1 n, m ^ (n - 1) + 1) % n

/-- Conjecture (Giuga, as stated in the entry): `a(n) = 0` only when `n` is `1` or a prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = 0 → n = 1 ∨ n.Prime := by
  sorry

end OMA.S_oeis_a201560


end

-- BEGIN oeis-a201560.R1
section

/-!
# Reduction R1 for oeis-a201560

`a n = 0` is the Giuga condition `n ∣ 1 + ∑_{m=1}^{n-1} m ^ (n - 1)`. The case `n = 1` is
allowed by the statement; for `n > 1` split by whether `n` is squarefree. `H1`
(non-squarefree `n` never satisfy it) is the classical easy half, since modulo a prime `p`
with `p ^ 2 ∣ n` the sum vanishes. `H2` is the squarefree case, the open core of Giuga's
conjecture.
-/

namespace OMA.R_oeis_a201560_R1

open OMA.S_oeis_a201560

/-- Non-squarefree `n > 1` never satisfy the condition. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ Squarefree n → a n ≠ 0

/-- The squarefree case. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → a n = 0 → n.Prime
end OMA.R_oeis_a201560_R1
end
-- STEP oeis-a201560.R1.H1
example : OMA.R_oeis_a201560_R1.H1 := by
  unfold OMA.R_oeis_a201560_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a201560.R1.H1
-- END oeis-a201560.R1

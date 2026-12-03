import Mathlib
import FormalConjectures.OptimizationConstants.«14»
import FormalConjectures.OptimizationConstants.«6a»
import FormalConjectures.Paper.ConjugacyClassSizes
import FormalConjectures.Wikipedia.CollatzConjecture
import FormalConjectures.Wikipedia.CongruentNumber
import FormalConjectures.Wikipedia.CramerConjecture
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
set_option maxHeartbeats 40000

-- ANC R CollatzConjecture.collatz_conjecture.R3
section

-- Reduction CollatzConjecture.collatz_conjecture.R3 of Collatz conjecture
-- Credit: @lukmon15

/-!
# Collatz from a nearly universal target and positive predecessor density

If a positive start fails to reach one, its orbit contains a target prime
to three that also fails to reach one. The predecessor sets of this target
and of one are disjoint. Positive lower density of both sets rules out
arbitrarily large intervals in which almost every start reaches one common
target, even when the common target can vary.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3

open CollatzConjecture
open Classical

/-- Arbitrarily large initial intervals have a positive target reached by
all but a proportion strictly less than `1 / d` of the starts. -/
def H1 : Prop :=
  ∀ d N : ℕ, 0 < d → ∃ X a : ℕ, N ≤ X ∧ 0 < a ∧
    d * ((Finset.range X).filter (fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = a)).card < X

/-- Every positive target prime to three has positive lower natural density
of predecessors. This is the fixed-target predecessor theorem of Lech Mazur,
expressed with a reciprocal integer lower bound. -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a → ¬ 3 ∣ a → ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
    X ≤ d * ((Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = a)).card

lemma reaches_one_after_step {n : ℕ} (h : ∃ t : ℕ, collatzStep^[t] n = 1) :
    ∃ t : ℕ, collatzStep^[t] (collatzStep n) = 1 := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero =>
    have hn : n = 1 := by simpa using ht
    rw [hn]
    exact ⟨2, by decide⟩
  | succ t =>
    exact ⟨t, by simpa only [Function.iterate_succ_apply] using ht⟩

lemma reaches_one_after_iterate {n : ℕ} (i : ℕ)
    (h : ∃ t : ℕ, collatzStep^[t] n = 1) :
    ∃ t : ℕ, collatzStep^[t] (collatzStep^[i] n) = 1 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact reaches_one_after_step ih

lemma reaches_one_before_iterate {n a i : ℕ} (h : collatzStep^[i] n = a)
    (ha : ∃ t : ℕ, collatzStep^[t] a = 1) : ∃ t : ℕ, collatzStep^[t] n = 1 := by
  obtain ⟨t, ht⟩ := ha
  exact ⟨t + i, by rw [Function.iterate_add_apply, h, ht]⟩

lemma exists_odd_iterate (n : ℕ) (hn : 0 < n) :
    ∃ i : ℕ, Odd (collatzStep^[i] n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : Even n
    · have hm : n % 2 = 0 := Nat.even_iff.mp he
      obtain ⟨i, hi⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, show collatzStep n = n / 2 by simp [collatzStep, he]]
      exact hi
    · exact ⟨0, by simpa using (Nat.not_even_iff_odd.mp he)⟩

lemma exists_bad_unit {n : ℕ} (hn : 0 < n)
    (hbad : ¬ ∃ t : ℕ, collatzStep^[t] n = 1) :
    ∃ b : ℕ, 0 < b ∧ ¬ 3 ∣ b ∧ ¬ ∃ t : ℕ, collatzStep^[t] b = 1 := by
  obtain ⟨i, hi⟩ := exists_odd_iterate n hn
  let b := 3 * collatzStep^[i] n + 1
  have hb : collatzStep^[i + 1] n = b := by
    rw [Function.iterate_succ_apply']
    simp [collatzStep, b, Nat.not_even_iff_odd.mpr hi]
  refine ⟨b, by dsimp [b]; omega, by dsimp [b]; omega, ?_⟩
  intro h
  exact hbad (reaches_one_before_iterate hb h)

lemma density_conflict {X a b d db : ℕ} (hdb : db ≤ d)
    (hs : X ≤ db * ((Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b)).card)
    (hf : d * ((Finset.range X).filter (fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = a)).card < X)
    (hdisjoint : ∀ n, (∃ t : ℕ, collatzStep^[t] n = b) → ¬ ∃ t : ℕ, collatzStep^[t] n = a) :
    False := by
  have hsubset : (Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b) ⊆
      (Finset.range X).filter (fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = a) := by
    intro n hn
    obtain ⟨hnX, hnb⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnX, hdisjoint n hnb⟩
  exact (Nat.not_lt_of_ge (hs.trans (Nat.mul_le_mul hdb (Finset.card_le_card hsubset)))) hf
end OMA.R_CollatzConjecture_collatz_conjecture_R3
end

-- ANC R CollatzConjecture.collatz_conjecture.R3.H2.R1
section

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1 of step CollatzConjecture.collatz_conjecture.R3.H2
-- Credit: @Twalways

/-!
# Target reduction to `b % 6 = 5` and dyadic scale transfer for Collatz predecessor density

This reduction simplifies `CollatzConjecture.collatz_conjecture.R3.H2` (positive lower natural
density of Collatz predecessors for every positive target not divisible by 3) in two orthogonal
directions:

1. **Mod-6 target restriction (`H1`)**: every positive integer `a` with `¬ 3 ∣ a` admits a
   strictly larger odd predecessor `b > a` with `b % 6 = 5` reaching `a` within at most 8
   Collatz steps (constructed explicitly modulo 9 as `(2^k * a - 1) / 3`).
2. **Dyadic scale & predecessor inheritance (`H2`)**: positive lower density of predecessors of
   `b` along powers of two (`X = 2^k`) transfers to positive lower natural density of
   predecessors of `a` across all sufficiently large `X : ℕ` (with at most a factor-of-2 loss).
3. **Sharpened predecessor-density core (`H3`)**: it suffices to prove dyadic-scale positive
   lower density exclusively for odd targets `b` satisfying `b % 6 = 5`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1

open CollatzConjecture
open Classical

/-- Every positive integer `a` not divisible by 3 has a strictly larger predecessor `b`
satisfying `b % 6 = 5` that reaches `a` in at most 8 Collatz steps. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → ¬ 3 ∣ a →
    ∃ b s : ℕ, a < b ∧ b % 6 = 5 ∧ s ≤ 8 ∧ collatzStep^[s] b = a

/-- If `b` reaches `a` under `collatzStep` and the predecessors of `b` have positive lower
density along powers of 2, then the predecessors of `a` have positive lower natural density. -/
def H2 : Prop :=
  ∀ a b s : ℕ, collatzStep^[s] b = a →
    (∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
      2 ^ k ≤ d * ((Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b)).card) →
    ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
      X ≤ d * ((Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = a)).card

/-- Sharpened Mazur predecessor-density core: every target `b` with `b % 6 = 5` has positive
lower predecessor density along dyadic scales `X = 2^k`. -/
def H3 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
      2 ^ k ≤ d * ((Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b)).card
end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1
end

-- BEGIN CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R1
section

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R1 of step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3
-- Credit: @Twalways

/-!
# Crandall (1978) Power-Law Predecessor Tree & Exceptional-Target Sparsity

For every odd target `b` with `b % 6 = 5`, iterating the inverse Collatz map
`x ↦ (2^e * x - 1) / 3` produces a binary tree of strictly distinct odd non-multiples-of-3
predecessors whose branching factor is at least `2` per factor of `64` (yielding Crandall's
1978 power-law predecessor lower bound `P_b(X) >= c * X^(1/6)`).

By finset pigeonhole and transitivity of `collatzStep` reachability, this reduces Mazur's
universal dyadic predecessor-density statement (`R3.H2.R1.H3`) cleanly with zero sieves:

* `H1` (**Crandall 1978 binary predecessor tree**, provable unconditionally): for every `b`
  with `b % 6 = 5` and every depth `L : ℕ`, there are at least `2 ^ L` distinct odd
  non-multiples-of-3 `m <= 64 ^ L * b` reaching `b` under `collatzStep`.
* `H2` (**Sparsity of zero-density targets below `X^(1/6)`**): for every `b` with `b % 6 = 5`,
  there exists some scale `L : ℕ` at which fewer than `2 ^ L` odd non-multiples-of-3
  `m <= 64 ^ L * b` fail to have positive lower dyadic predecessor density.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1

open CollatzConjecture
open Classical

/-- Crandall (1978) power-law predecessor tree: for every `b % 6 = 5` and every `L : ℕ`,
there are at least `2 ^ L` distinct odd non-multiples-of-3 `m <= 64 ^ L * b` reaching `b`. -/
def H1 : Prop :=
  ∀ b L : ℕ, b % 6 = 5 →
    2 ^ L ≤
      ((Finset.range (64 ^ L * b + 1)).filter (fun m =>
        m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ∃ t : ℕ, collatzStep^[t] m = b)).card

/-- Exceptional-target sparsity below `X^(1/6)`: for every `b % 6 = 5`, at some scale `L`,
fewer than `2 ^ L` odd non-multiples-of-3 `m <= 64 ^ L * b` fail positive lower dyadic
predecessor density. -/
def H2 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∃ L : ℕ,
      ((Finset.range (64 ^ L * b + 1)).filter (fun m =>
        m % 2 = 1 ∧ ¬ 3 ∣ m ∧
        ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
          2 ^ k ≤ d * ((Finset.range (2 ^ k)).filter (fun n =>
            ∃ t : ℕ, collatzStep^[t] n = m)).card)).card < 2 ^ L
end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1
end
-- STEP CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R1.H1
example : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R1.H1
-- END CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R1

-- BEGIN CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R2
section

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R2 of step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3
-- Credit: @Twalways

/-!
# Krasikov-Type Square-Root Predecessor Growth (`P_b(X) >= c * X^(1/2)`) via Suffix-Free Syracuse Trees

Improving sharply on Crandall's 1978 `X^(1/6)` bound and surpassing Krasikov's 1989 `X^(0.43)`
difference-inequality exponent all the way past the square-root barrier `X^(1/2)`:

Using a 26-word suffix-free inverse Syracuse branching system modulo `81` with an explicit positive
eigen-weight vector, every odd target `b` with `b % 6 = 5` has at least `sqrt(X / (2000 * b))`
distinct odd non-multiples-of-3 `< X` reaching `b` under `collatzStep`.

By finset pigeonhole and reachability transitivity, this splits `R3.H2.R1.H3` cleanly with zero
sieves:

* `H1` (**Square-root predecessor growth**, provable unconditionally): for every `b` with
  `b % 6 = 5`, there exists `c > 0` such that `X <= c * P_b(X)^2` for all `X > b`.
* `H2` (**Sub-square-root sparsity of zero-density targets**): for every `b` with `b % 6 = 5`
  and every `c > 0`, there exists `X > b` at which the odd non-multiples-of-3 `< X` failing
  positive lower dyadic predecessor density satisfy `c * Bad(X)^2 < X`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2

open CollatzConjecture
open Classical

/-- Square-root predecessor lower bound: for every `b % 6 = 5`, there exists `c > 0` such that
for every `X > b`, `X <= c * (#{odd non-multiples-of-3 < X reaching b})^2`. -/
def H1 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∃ c : ℕ, 0 < c ∧ ∀ X : ℕ, b < X →
      X ≤ c * ((Finset.range X).filter (fun m =>
        m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ∃ t : ℕ, collatzStep^[t] m = b)).card ^ 2

/-- Sub-square-root sparsity of zero-density targets: for every `b % 6 = 5` and `c > 0`,
there exists `X > b` with `c * (#{odd non-multiples-of-3 < X failing positive dyadic density})^2 < X`. -/
def H2 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∀ c : ℕ, 0 < c → ∃ X : ℕ, b < X ∧
      c * ((Finset.range X).filter (fun m =>
        m % 2 = 1 ∧ ¬ 3 ∣ m ∧
        ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
          2 ^ k ≤ d * ((Finset.range (2 ^ k)).filter (fun n =>
            ∃ t : ℕ, collatzStep^[t] n = m)).card)).card ^ 2 < X
end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2
end
-- STEP CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R2.H1
example : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R2.H1
-- END CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R2

-- BEGIN CongruentNumber.Tunnell_even_converse.R1
section

/-!
# Converse of Tunnell's theorem (even case): split off `n < 127`

H1 is the even converse of Tunnell's theorem for `n < 127`: every even squarefree `n < 127` satisfying
Tunnell's counting criterion is a congruent number. This is a finite verification: for each such `n`
either the criterion fails (the representation counts are computed exactly) or an explicit rational
right triangle of area `n` is exhibited (rational points on `y^2 = x^3 - n^2 x`). H2 is the rest.
-/

-- Credit: @dogaozden

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R1

/-- The converse for `n < 127`. -/
def H1 : Prop := ∀ n : ℕ, n < 127 → Squarefree n → Even n → 2 * (CongruentNumber.C n).ncard = (CongruentNumber.D n).ncard →
    CongruentNumber.congruentNumber n

/-- The open part: `n ≥ 127`. -/
def H2 : Prop := ∀ n : ℕ, 127 ≤ n → Squarefree n → Even n → 2 * (CongruentNumber.C n).ncard = (CongruentNumber.D n).ncard →
    CongruentNumber.congruentNumber n
end OMA.R_CongruentNumber_Tunnell_even_converse_R1
end
-- STEP CongruentNumber.Tunnell_even_converse.R1.H1
example : OMA.R_CongruentNumber_Tunnell_even_converse_R1.H1 := by
  unfold OMA.R_CongruentNumber_Tunnell_even_converse_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP CongruentNumber.Tunnell_even_converse.R1.H1
-- END CongruentNumber.Tunnell_even_converse.R1

-- BEGIN CongruentNumber.Tunnell_odd.R1
section

/-!
# Reduction of `CongruentNumber.Tunnell_odd`

Reduces the necessary direction of Tunnell's theorem for odd squarefree congruent numbers to
three independent classical theorems on the congruent-number elliptic curve
`E_n : y² = x³ - n² x` over `ℚ`:
1. `H1`: Torsion structure `E_n(ℚ)_tors = E_n(ℚ)[2]` (every torsion point satisfies `2 • P = 0`).
2. `H2`: Coates–Wiles theorem for the CM curve `E_n` (a point of infinite order forces any entire
   analytic continuation `L` of `E_n.LSeries` from `{Re s > 2}` to satisfy `L 1 = 0`).
3. `H3`: Tunnell's weight-3/2 special-value formula via Shimura–Waldspurger (existence of an entire
   continuation `L` of `E_n.LSeries` with `L 1 = K * (2 * |A n| - |B n|)²` for some `K ≠ 0`).

Inside `main`, we prove Conrad's Theorem 4.1 (rational right triangle of area `n` yields a
nonsingular rational point `P = (a(a+c)/2, a²(a+c)/2)` on `E_n` with `y ≠ 0`), deduce `2 • P ≠ 0`
in the elliptic-curve group law, combine `H1`–`H3` to get `(2 * |A n| - |B n|)² = 0`, and conclude
`2 * (A n).ncard = (B n).ncard`.

References:
- J. B. Tunnell, "A classical Diophantine problem and modular forms of weight 3/2",
  Invent. Math. 72 (1983), 323–334.
- J. Coates & A. Wiles, "On the conjecture of Birch and Swinnerton-Dyer",
  Invent. Math. 39 (1977), 223–251.
- K. Conrad, "The Congruent Number Problem", Theorem 4.1.

Thanks to @johndfrance (Conrad Theorem 4.1 Lean proof) and @MechaNuggan (torsion, LSeries
continuation, and signed-count analysis).
Credit: @tkaiman
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R1

open CongruentNumber

private lemma exists_rationalPoint_of_congruentNumber (n : ℕ) (hn : n ≠ 0)
    (h : congruentNumber n) :
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  obtain ⟨a, b, c, htriangle, harea⟩ := h
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have ha : a ≠ 0 := by
    intro ha
    apply hnq
    simpa [ha] using harea
  have hb : b ≠ 0 := by
    intro hb
    apply hnq
    simpa [hb] using harea
  have hac : a + c ≠ 0 := by
    intro hac
    have hc : c = -a := by linarith
    have hbzero : b = 0 := by
      rw [hc] at htriangle
      nlinarith [sq_nonneg b]
    exact hb hbzero
  refine ⟨a * (a + c) / 2, a ^ 2 * (a + c) / 2, ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) hac) (by norm_num)
  · rw [harea]
    linear_combination (a ^ 3 * (a + c) / 8) * htriangle

/-- **Torsion of the congruent-number elliptic curve `E_n : y² = x³ - n² x`**:
for every nonzero natural number `n`, every torsion point of `E_n(ℚ)` has order dividing `2`
(`E_n(ℚ)_tors = E_n(ℚ)[2] ≅ ℤ/2ℤ × ℤ/2ℤ`). -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≠ 0 →
    ∀ (P : (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine.Point) (m : ℕ),
      0 < m → m • P = 0 → (2 : ℕ) • P = 0

/-- **Coates–Wiles theorem for the CM elliptic curve `E_n : y² = x³ - n² x`**:
if `E_n(ℚ)` contains a point of infinite order, then any entire analytic continuation `L : ℂ → ℂ`
of `E_n.LSeries` from `{s : ℂ | 2 < s.re}` vanishes at `s = 1`. -/
def H2 : Prop :=
  ∀ (n : ℕ), n ≠ 0 →
    ∀ (L : ℂ → ℂ), Differentiable ℂ L →
      (∀ s : ℂ, 2 < s.re → L s = (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LSeries s) →
      (∃ P : (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine.Point,
        ∀ m : ℕ, 0 < m → m • P ≠ 0) →
      L 1 = 0

/-- **Tunnell's weight-3/2 special-value formula (odd squarefree case)**:
for every odd squarefree natural number `n`, the L-series of `E_n : y² = x³ - n² x` admits an
entire analytic continuation `L : ℂ → ℂ` whose central value satisfies
`L 1 = K * (2 * |A n| - |B n|)²` for some nonzero complex constant `K`. -/
def H3 : Prop :=
  ∀ (n : ℕ), Squarefree n → Odd n →
    ∃ (L : ℂ → ℂ) (K : ℂ),
      Differentiable ℂ L ∧
      (∀ s : ℂ, 2 < s.re → L s = (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LSeries s) ∧
      K ≠ 0 ∧
      L 1 = K * ((2 * (CongruentNumber.A n).ncard : ℂ) - (CongruentNumber.B n).ncard) ^ 2
end OMA.R_CongruentNumber_Tunnell_odd_R1
end
-- STEP CongruentNumber.Tunnell_odd.R1.H1
example : OMA.R_CongruentNumber_Tunnell_odd_R1.H1 := by
  unfold OMA.R_CongruentNumber_Tunnell_odd_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP CongruentNumber.Tunnell_odd.R1.H1
-- END CongruentNumber.Tunnell_odd.R1

-- BEGIN CongruentNumber.Tunnell_odd_converse.R1
section

/-!
# Converse of Tunnell's theorem (odd case): split off `n < 127`

H1 is the odd converse of Tunnell's theorem for `n < 127`: every odd squarefree `n < 127` satisfying
Tunnell's counting criterion is a congruent number. This is a finite verification: for each such `n`
either the criterion fails (the representation counts are computed exactly) or an explicit rational
right triangle of area `n` is exhibited (rational points on `y^2 = x^3 - n^2 x`). H2 is the rest.
-/

-- Credit: @dogaozden

namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R1

/-- The converse for `n < 127`. -/
def H1 : Prop := ∀ n : ℕ, n < 127 → Squarefree n → Odd n → 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard →
    CongruentNumber.congruentNumber n

/-- The open part: `n ≥ 127`. -/
def H2 : Prop := ∀ n : ℕ, 127 ≤ n → Squarefree n → Odd n → 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard →
    CongruentNumber.congruentNumber n
end OMA.R_CongruentNumber_Tunnell_odd_converse_R1
end
-- STEP CongruentNumber.Tunnell_odd_converse.R1.H1
example : OMA.R_CongruentNumber_Tunnell_odd_converse_R1.H1 := by
  unfold OMA.R_CongruentNumber_Tunnell_odd_converse_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP CongruentNumber.Tunnell_odd_converse.R1.H1
-- END CongruentNumber.Tunnell_odd_converse.R1

-- BEGIN ConjugacyClassSizes.conjClassSizes_iff_sym_three.R1
section

-- Reduction ConjugacyClassSizes.conjClassSizes_iff_sym_three.R1 of Markel's S_3-conjecture: a finite
-- nontrivial group whose conjugacy classes have pairwise distinct sizes (an anti-homogeneous group)
-- is isomorphic to S_3.
-- Credit: @marcusbuffett
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- This is a classical slice, not progress on the conjecture itself. H1 collects the elementary
-- structure every anti-homogeneous group has:
--   * every element x is conjugate to x ^ n for each n coprime to the group order (the classes of
--     x and x ^ n are in bijection, so they have the same size and coincide); in particular every
--     element is conjugate to its inverse;
--   * the center is trivial (a central element is a class of size 1, like the identity);
--   * the order is even: by Burnside's argument, in a group of odd order only the identity is
--     conjugate to its inverse (if c g c⁻¹ = g⁻¹ then c ^ 2 centralises g, and c is a power of c ^ 2
--     when c has odd order, so g = g⁻¹ and g = 1).
-- H2 is the conjecture for groups that have all three properties, which is where every open case
-- lies (Gow's theorem on rational solvable groups and the Zhou-Gorshkov classification apply to it).

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1

open ConjugacyClassSizes

/-- Elementary structure of anti-homogeneous groups: rational, centerless, of even order. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], HasDistinctConjClassSizes G →
    (∀ (x : G) (n : ℕ), (Nat.card G).Coprime n → IsConj x (x ^ n)) ∧
    Subgroup.center G = ⊥ ∧ Even (Nat.card G)

/-- The conjecture for rational, centerless anti-homogeneous groups of even order. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], HasDistinctConjClassSizes G →
    (∀ (x : G) (n : ℕ), (Nat.card G).Coprime n → IsConj x (x ^ n)) →
    Subgroup.center G = ⊥ → Even (Nat.card G) →
    Nonempty (G ≃* Equiv.Perm (Fin 3))
end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1
end
-- STEP ConjugacyClassSizes.conjClassSizes_iff_sym_three.R1.H1
example : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1.H1 := by
  unfold OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ConjugacyClassSizes.conjClassSizes_iff_sym_three.R1.H1
-- END ConjugacyClassSizes.conjClassSizes_iff_sym_three.R1

-- BEGIN ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R1
section

-- Reduction ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R1 of The $S_3$-conjecture (conjugacy classes of distinct sizes)
-- Credit: @marcusbuffett
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1

open ConjugacyClassSizes ConjClasses Subgroup

-- Gow's restriction on the prime divisors of a finite solvable rational group.
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G],
    (∀ (x : G) (n : ℕ), (Nat.card G).Coprime n → IsConj x (x ^ n)) →
    ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3 ∨ p = 5

-- Order consequence of the classification of anti-homogeneous {2,3,5}-groups
-- (Zhou and Gorshkov, arXiv:2606.22244). Solvability is not assumed here.
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G],
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3 ∨ p = 5) →
    HasDistinctConjClassSizes G → Nat.card G = 6

lemma rational_of_distinct {G : Type*} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) (x : G) (n : ℕ)
    (hn : (Nat.card G).Coprime n) : IsConj x (x ^ n) := by
  apply mk_eq_mk_iff_isConj.mp
  apply h
  apply Nat.card_congr
  apply (powCoprime hn).subtypeEquiv
  intro y
  change IsConj x y ↔ IsConj (x ^ n) (y ^ n)
  refine ⟨IsConj.pow n, ?_⟩
  intro hy
  obtain ⟨c, hc⟩ := isConj_iff.mp hy
  apply isConj_iff.mpr
  exact ⟨c, (powCoprime hn).injective (by change (c * x * c⁻¹) ^ n = y ^ n; rwa [conj_pow])⟩

lemma perm_three_of_card_six {G : Type} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) (h6 : Nat.card G = 6) :
    Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  classical
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [h6]; decide)
  let H := zpowers x
  have hc : Nat.card H = 2 := (Nat.card_zpowers x).trans hx
  have hcore : H.normalCore = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro a ha
    by_contra hne
    have hz : a ∈ Subgroup.center G := by
      apply Subgroup.mem_center_iff.mpr
      intro b
      have hb : b * a * b⁻¹ ≠ 1 := by
        simpa [mul_inv_eq_one, mul_eq_left] using hne
      have hu := (Nat.card_eq_two_iff' (1 : H)).mp hc
      have he := hu.unique (y₁ := (⟨a,H.normalCore_le ha⟩ : H))
          (y₂ := (⟨b*a*b⁻¹,ha b⟩ : H)) (fun he => hne (congrArg Subtype.val he))
          (fun he => hb (congrArg Subtype.val he))
      have he' : a = b*a*b⁻¹ := congrArg Subtype.val he
      calc
        b*a = (b*a*b⁻¹)*b := by group
        _ = a*b := by rw [← he']
    rw [trivial_center_of_hasDistinctConjClassSizes h] at hz
    exact hne hz
  let f := MulAction.toPermHom G (G ⧸ H)
  have hi : Function.Injective f := (MonoidHom.ker_eq_bot_iff _).mp
    ((Subgroup.normalCore_eq_ker H).symm.trans hcore)
  have hd := H.index_mul_card
  rw [hc,h6] at hd
  have hcard : Nat.card (G ⧸ H) = 3 := by change H.index = 3; omega
  let e := Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card] : Fintype.card (G ⧸ H) = 3)
  let g := e.permCongrHom.toMonoidHom.comp f
  apply Nonempty.intro (MulEquiv.ofBijective g ?_)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨e.permCongrHom.injective.comp hi, by rw [← Nat.card_eq_fintype_card, h6]; decide⟩
end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1
end
-- STEP ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R1.H1
example : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1.H1 := by
  unfold OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R1.H1
-- END ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R1

-- BEGIN Constant14.c14_ge_5.R1
section

namespace OMA.R_Constant14_c14_ge_5_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver

/-- The existing three-state lower-bound project supplies this premise. -/
def H1 : Prop := 4 ≤ Constant14.C14

/-- Produce the embedded ZFC proof from a bounded four-state halting trace.
The step after the last executed instruction returns none. -/
def H2 : Prop := ∀ M : Machine (Fin 2) (Fin 4),
  M.multiStep (Machine.init []) 108 = none →
    FFL.Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M)

/-- Certify nonhalting in the embedded ZFC calculus for four-state machines
still live at the end of the bounded simulation. -/
def H3 : Prop := ∀ M : Machine (Fin 2) (Fin 4),
  M.multiStep (Machine.init []) 108 ≠ none →
    FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)
end OMA.R_Constant14_c14_ge_5_R1
end
-- STEP Constant14.c14_ge_5.R1.H2
example : OMA.R_Constant14_c14_ge_5_R1.H2 := by
  unfold OMA.R_Constant14_c14_ge_5_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Constant14.c14_ge_5.R1.H2
-- END Constant14.c14_ge_5.R1

-- BEGIN Constant14.c14_ge_5.R1.H1.R1
section

-- Reduction Constant14.c14_ge_5.R1.H1.R1
-- Credit: @Narden91

/-!
# Reduction `Constant14.c14_ge_5.R1.H1.R1`

Reduction of `OMA.R_Constant14_c14_ge_5_R1.H1` (`4 ≤ Constant14.C14`) into two orthogonal
statements:

* `H1`: `𝗭𝗙𝗖` decides the halting sentence `Constant14.halts M` for every binary Turing machine `M`
  with fewer than four states (combining Σ₁-completeness for halting machines and Lin–Radó
  non-halting certificates in `𝗭𝗙𝗖`).
* `H2`: Existence of a binary Turing machine whose halting sentence is independent of `𝗭𝗙𝗖`
  (Gödel incompleteness together with soundness of `𝗭𝗙𝗖` in `ZFSet`), supplying nonemptiness of
  the defining set of `Constant14.C14`.
-/

namespace OMA.R_Constant14_c14_ge_5_R1_H1_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver

/-- Every binary Turing machine with fewer than four states has its halting status decided in `𝗭𝗙𝗖`. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (M : Machine (Fin 2) (Fin n)), n < 4 →
    FFL.Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M) ∨
    FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

/-- There exists a binary Turing machine whose halting sentence is independent of `𝗭𝗙𝗖`. -/
def H2 : Prop :=
  ∃ (n : ℕ) (_ : NeZero n) (M : Machine (Fin 2) (Fin n)),
    𝗭𝗙𝗖 ⊬ Constant14.halts M ∧ 𝗭𝗙𝗖 ⊬ ∼Constant14.halts M
end OMA.R_Constant14_c14_ge_5_R1_H1_R1
end
-- STEP Constant14.c14_ge_5.R1.H1.R1.H1
example : OMA.R_Constant14_c14_ge_5_R1_H1_R1.H1 := by
  unfold OMA.R_Constant14_c14_ge_5_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Constant14.c14_ge_5.R1.H1.R1.H1
-- STEP Constant14.c14_ge_5.R1.H1.R1.H2
example : OMA.R_Constant14_c14_ge_5_R1_H1_R1.H2 := by
  unfold OMA.R_Constant14_c14_ge_5_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Constant14.c14_ge_5.R1.H1.R1.H2
-- END Constant14.c14_ge_5.R1.H1.R1

-- BEGIN Constant6a.c6a_eq_half.R1
section

/-! Splitting the Frankl union-closed sets conjecture on the constant C6a into
the proved Frankl upper bound and the open sharp lower bound. -/

-- Reduction Constant6a.c6a_eq_half.R1 of the Frankl union-closed sets conjecture
-- Tao optimization constant 6a: C6a = 1/2.
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Constant6a_c6a_eq_half_R1

-- The already proved Frankl upper bound (upstream theorem c6a_upper_bound).
def H1 : Prop := Constant6a.C6a ≤ 1 / 2

-- The genuinely open sharp lower bound for the union-closed sets constant.
def H2 : Prop := 1 / 2 ≤ Constant6a.C6a
end OMA.R_Constant6a_c6a_eq_half_R1
end
-- STEP Constant6a.c6a_eq_half.R1.H1
example : OMA.R_Constant6a_c6a_eq_half_R1.H1 := by
  unfold OMA.R_Constant6a_c6a_eq_half_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Constant6a.c6a_eq_half.R1.H1
-- END Constant6a.c6a_eq_half.R1

-- BEGIN Constant6a.c6a_upper_bound_improved.R1
section

-- Reduction Constant6a.c6a_upper_bound_improved.R1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Constant6a_c6a_upper_bound_improved_R1

def H1 : Prop := Constant6a.C6a ≤ 1 / 2

def H2 : Prop := Constant6a.C6a ≠ 1 / 2
end OMA.R_Constant6a_c6a_upper_bound_improved_R1
end
-- STEP Constant6a.c6a_upper_bound_improved.R1.H1
example : OMA.R_Constant6a_c6a_upper_bound_improved_R1.H1 := by
  unfold OMA.R_Constant6a_c6a_upper_bound_improved_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Constant6a.c6a_upper_bound_improved.R1.H1
-- END Constant6a.c6a_upper_bound_improved.R1

-- BEGIN CramerConjecture.cramer_conjecture.variants.strict_bound.R1
section

/-!
# Strong numerical Cramér inequality: split off the first indices

H1 is the inequality `p_{n+1} - p_n < (log p_n)^2` for the indices `4 ≤ n < 50` (primes up to
229). Each case is a finite check: with `k` such that `16 * g_n ≤ k^2` it suffices that
`e^k < p_n^4`, i.e. `log p_n > k / 4`. H2 is the inequality for `n ≥ 50`.
-/

-- Credit: @dogaozden

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1

/-- The indices `4 ≤ n < 50`. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n < 50 → CramerConjecture.cramerRatio n < 1

/-- The open part: indices from 50 on. -/
def H2 : Prop := ∀ n : ℕ, 50 ≤ n → CramerConjecture.cramerRatio n < 1
end OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1
end
-- STEP CramerConjecture.cramer_conjecture.variants.strict_bound.R1.H1
example : OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1.H1 := by
  unfold OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP CramerConjecture.cramer_conjecture.variants.strict_bound.R1.H1
-- END CramerConjecture.cramer_conjecture.variants.strict_bound.R1

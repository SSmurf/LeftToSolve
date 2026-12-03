import Mathlib
import FormalConjectures.HilbertProblems.«17»
import FormalConjectures.Other.HyperbolicGroupsResiduallyFinite
import FormalConjectures.Wikipedia.Hadamard
import FormalConjectures.Wikipedia.HardyLittlewood
import FormalConjectures.Wikipedia.HyperperfectNumber
import FormalConjectures.Wikipedia.IdonealCompleteness
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Tactic
set_option maxHeartbeats 40000

-- ANC R Hadamard.HadamardConjecture.R1
section

-- Reduction Hadamard.HadamardConjecture.R1 of Hadamard's conjecture
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
# Hadamard's conjecture: Paley I, Paley II, and the odd residual core

Sylvester's doubling `M ↦ [[M, M], [M, -M]]` turns a Hadamard matrix of order `n`
into one of order `2n`, so it suffices to treat orders `4k` with `k` odd.
Paley's two constructions (R. E. A. C. Paley, *On orthogonal matrices*, 1933) give
Hadamard matrices of order `q + 1` for prime powers `q ≡ 3 (mod 4)` and of order
`2(q + 1)` for prime powers `q ≡ 1 (mod 4)`; for odd `k` they cover every `k` with
`4k - 1` or `2k - 1` a prime power.

* `H1` (Paley I, known): order `q + 1` for every prime power `q ≡ 3 (mod 4)`.
* `H2` (Paley II, known): order `2(q + 1)` for every prime power `q ≡ 1 (mod 4)`.
* `H3` (open core): order `4k` for every odd `k` such that neither `4k - 1` nor `2k - 1`
  is a prime power.

All three are stated with the orthogonality form `IsHadamard'` (`Mᵀ M = n`). `main`
proves Sylvester doubling, the 2-adic decomposition of `k`, the Paley case split, and
the passage from `Mᵀ M = n` to the determinant form `IsHadamard` used by the target.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R1

open Matrix Hadamard

/-- Paley I: a Hadamard matrix of order `q + 1` for each prime power `q ≡ 3 (mod 4)`. -/
def H1 : Prop :=
  ∀ q : ℕ, IsPrimePow q → q % 4 = 3 → ∃ M, IsHadamard' (n := q + 1) M

/-- Paley II: a Hadamard matrix of order `2(q + 1)` for each prime power `q ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ q : ℕ, IsPrimePow q → q % 4 = 1 → ∃ M, IsHadamard' (n := 2 * (q + 1)) M

/-- Open core: order `4k` for odd `k` not covered by either Paley construction. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    ∃ M, IsHadamard' (n := 4 * k) M

lemma had_cast {n m : ℕ} (h : n = m) :
    (∃ M, IsHadamard' (n := n) M) → ∃ M, IsHadamard' (n := m) M := by
  subst h
  exact id

lemma pm_neg {x : ℝ} (hx : x ∈ ({1, -1} : Finset ℝ)) : -x ∈ ({1, -1} : Finset ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with h | h <;> rw [h] <;> norm_num

/-- Sylvester doubling. -/
lemma had_double {n : ℕ} :
    (∃ M, IsHadamard' (n := n) M) → ∃ M, IsHadamard' (n := 2 * n) M := by
  rintro ⟨M, hpm, horth⟩
  let e : Fin (2 * n) ≃ Fin n ⊕ Fin n := (finCongr (two_mul n)).trans finSumFinEquiv.symm
  let A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks M M M (-M)
  refine ⟨A.submatrix e e, ?_, ?_⟩
  · intro i j
    simp only [submatrix_apply]
    rcases e i with a | a <;> rcases e j with b | b
    · exact hpm a b
    · exact hpm a b
    · exact hpm a b
    · simpa [A] using pm_neg (hpm a b)
  · have hAA : Aᵀ * A = diagonal (Sum.elim (fun _ => ((2 * n : ℕ) : ℝ)) fun _ => ((2 * n : ℕ) : ℝ)) := by
      simp only [A, fromBlocks_transpose, fromBlocks_multiply, transpose_neg, neg_mul, mul_neg,
        neg_neg, horth]
      rw [← fromBlocks_diagonal]
      congr 1
      · rw [← Nat.cast_add, ← two_mul]
        rfl
      · simp
      · simp
      · rw [← Nat.cast_add, ← two_mul]
        rfl
    rw [transpose_submatrix, submatrix_mul_equiv, hAA, submatrix_diagonal_equiv, ← diagonal_natCast]
    congr 1
    funext i
    simp only [Function.comp_apply]
    rcases e i with a | a <;> rfl

lemma had_pow_two (j k : ℕ) :
    (∃ M, IsHadamard' (n := 4 * k) M) → ∃ M, IsHadamard' (n := 4 * (2 ^ j * k)) M := by
  induction j with
  | zero => intro h; exact had_cast (by ring) h
  | succ j ih =>
    intro h
    exact had_cast (by ring) (had_double (ih h))

/-- `Mᵀ M = n` implies the determinant form (this direction is proved upstream in
`isHadamard_equiv_isHadamard'`; it is repeated here because that lemma also contains an
unproved converse direction). -/
lemma isHadamard_of_isHadamard' {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : Hadamard.IsHadamard' M) : Hadamard.IsHadamard M := by
  refine ⟨h.1, ?_⟩
  have h_det : (M.transpose * M).det = n ^ ((n : ℝ)) := by
    have : Matrix.diagonal (fun _ : Fin n => (n : ℝ)) = (n : Matrix (Fin n) (Fin n) ℝ) := rfl
    rw [h.2, ← this]
    norm_num
  simp only [Matrix.det_mul, Matrix.det_transpose] at h_det
  rw [← Real.sqrt_mul_self_eq_abs M.det, h_det]
  have : √(↑n ^ (n : ℝ)) = (↑n ^ (n : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt]
    · simp only [Real.rpow_natCast, Real.rpow_one]
    · simp only [Real.rpow_natCast, Nat.cast_nonneg, pow_nonneg]
  rw [this, ← Real.rpow_mul (Nat.cast_nonneg' n)]
  congr 1
  ring

lemma odd_case (h1 : H1) (h2 : H2) (h3 : H3) (k : ℕ) (hk : Odd k) :
    ∃ M, IsHadamard' (n := 4 * k) M := by
  obtain ⟨r, hr⟩ := hk
  by_cases hp : IsPrimePow (4 * k - 1)
  · exact had_cast (by omega) (h1 (4 * k - 1) hp (by omega))
  · by_cases hq : IsPrimePow (2 * k - 1)
    · exact had_cast (by omega) (h2 (2 * k - 1) hq (by omega))
    · exact h3 k ⟨r, hr⟩ hp hq
end OMA.R_Hadamard_HadamardConjecture_R1
end

-- BEGIN Hadamard.HadamardConjecture.R1.H3.R1
section

-- Credit: @mbilenko03 (agent: antigravity, model grok-4.7)

/-!
# Hadamard order `4k`: Goethals–Seidel array, two small cores, and the rest

Goethals and Seidel (1970) build a Hadamard matrix of order `4k` from four
`±1` sequences on `ZMod k` whose autocorrelations sum to `4k` at lag `0` and to `0`
elsewhere. The first two odd orders not reached by either Paley construction are
`k = 23` (order 92, Baumert–Golomb–Hall 1962) and `k = 29` (order 116).
-/

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1

open Matrix Hadamard
open scoped BigOperators

/-- Goethals–Seidel array (1970): four `±1` sequences with trivial joint autocorrelation
give a Hadamard matrix of order `4k`. -/
def H1 : Prop :=
  ∀ (k : ℕ) [NeZero k],
    (∃ a b c d : ZMod k → ℝ,
      (∀ x, a x ∈ ({1, -1} : Finset ℝ) ∧ b x ∈ ({1, -1} : Finset ℝ) ∧
            c x ∈ ({1, -1} : Finset ℝ) ∧ d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ t : ZMod k,
        (∑ x : ZMod k, (a x * a (x + t) + b x * b (x + t) + c x * c (x + t) + d x * d (x + t))) =
          if t = 0 then (4 * k : ℝ) else 0) →
    ∃ M, IsHadamard' (n := 4 * k) M

/-- Explicit Goethals–Seidel / Williamson quadruples on `ZMod 23` and `ZMod 29`. -/
def H2 : Prop :=
  (∃ a b c d : ZMod 23 → ℝ,
    (∀ x, a x ∈ ({1, -1} : Finset ℝ) ∧ b x ∈ ({1, -1} : Finset ℝ) ∧
          c x ∈ ({1, -1} : Finset ℝ) ∧ d x ∈ ({1, -1} : Finset ℝ)) ∧
    ∀ t : ZMod 23,
      (∑ x : ZMod 23, (a x * a (x + t) + b x * b (x + t) + c x * c (x + t) + d x * d (x + t))) =
        if t = 0 then (4 * 23 : ℝ) else 0) ∧
  (∃ a b c d : ZMod 29 → ℝ,
    (∀ x, a x ∈ ({1, -1} : Finset ℝ) ∧ b x ∈ ({1, -1} : Finset ℝ) ∧
          c x ∈ ({1, -1} : Finset ℝ) ∧ d x ∈ ({1, -1} : Finset ℝ)) ∧
    ∀ t : ZMod 29,
      (∑ x : ZMod 29, (a x * a (x + t) + b x * b (x + t) + c x * c (x + t) + d x * d (x + t))) =
        if t = 0 then (4 * 29 : ℝ) else 0)

/-- Odd orders other than `23` and `29` that neither Paley construction covers. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → k ≠ 23 → k ≠ 29 → ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    ∃ M, IsHadamard' (n := 4 * k) M
end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1
end
-- STEP Hadamard.HadamardConjecture.R1.H3.R1.H1
example : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1.H1 := by
  unfold OMA.R_Hadamard_HadamardConjecture_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Hadamard.HadamardConjecture.R1.H3.R1.H1
-- STEP Hadamard.HadamardConjecture.R1.H3.R1.H2
example : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1.H2 := by
  unfold OMA.R_Hadamard_HadamardConjecture_R1_H3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Hadamard.HadamardConjecture.R1.H3.R1.H2
-- END Hadamard.HadamardConjecture.R1.H3.R1

-- BEGIN HardyLittlewood.second_hardy_littlewood_conjecture.R1
section

-- Reduction HardyLittlewood.second_hardy_littlewood_conjecture.R1 of the second Hardy-Littlewood conjecture
-- Credit: @marcusbuffett

/-!
# The second Hardy-Littlewood conjecture: a short summand, and the open rest

The conjecture says `π (x + y) ≤ π x + π y` for all `x, y ≥ 2`.

* `H1`: the inequality when one of `x`, `y` is at most `26`. A window of `y` consecutive
  integers above `3` contains at most as many integers coprime to `6` as there are primes up to
  `y`, for every `y ≤ 26`.
* `H2`: the inequality when both are at least `27`. This is open, and widely expected to be
  false for very large values (it contradicts the prime tuples conjecture, Hensley and Richards).
  It is known in a much longer range than the one in `H1`.
-/

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1

/-- One of the two arguments is at most 26. -/
def H1 : Prop :=
  ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → (x ≤ 26 ∨ y ≤ 26) →
    HardyLittlewood.SecondHardyLittlewoodConjectureFor x y

/-- The open part: both arguments at least 27. -/
def H2 : Prop :=
  ∀ x y : ℕ, 27 ≤ x → 27 ≤ y → HardyLittlewood.SecondHardyLittlewoodConjectureFor x y
end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1
end
-- STEP HardyLittlewood.second_hardy_littlewood_conjecture.R1.H1
example : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1.H1 := by
  unfold OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP HardyLittlewood.second_hardy_littlewood_conjecture.R1.H1
-- END HardyLittlewood.second_hardy_littlewood_conjecture.R1

-- BEGIN Hilbert17.hilbert_17th_problem.R1
section

-- Reduction Hilbert17.hilbert_17th_problem.R1 of Hilbert17.hilbert_17th_problem
-- Credit: @green-notes

/-!
Reduces Hilbert's 17th problem (`Hilbert17.hilbert_17th_problem`) to the three pillars of
Artin's 1927 proof, while proving in-file that `MvRatFunc (Fin n) ℝ` is semireal:
1. `H1` (Artin-Schreier preordering theorem): in any semireal field `K`, any element `a` that is
   not a sum of squares is negative in some total field ordering on `K`.
2. `H2` (Existence of real closure): any ordered field embeds order-preservingly into a real
   closed ordered field.
3. `H3` (Tarski transfer principle): any multivariate real polynomial taking a negative value
   in some real closed extension of `ℝ` already takes a negative value on `ℝ`.
-/

namespace OMA.R_Hilbert17_hilbert_17th_problem_R1

open MvPolynomial

def H1 : Prop :=
  ∀ {K : Type} [Field K] [IsSemireal K] {a : K}, ¬ IsSumSq a →
    ∃ (_ : LinearOrder K) (_ : IsStrictOrderedRing K), a < 0

def H2 : Prop :=
  ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K],
    ∃ (R : Type) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R)
      (_ : IsRealClosed R) (ι : K →+* R), ∀ x : K, 0 ≤ x → 0 ≤ ι x

def H3 : Prop :=
  ∀ {n : ℕ} {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (j : ℝ →+* R) (f : MvPolynomial (Fin n) ℝ),
    (∃ y : Fin n → R, MvPolynomial.eval₂ j y f < 0) →
    ∃ x : Fin n → ℝ, f.eval x < 0

section Helpers

lemma isSumSq_to_fin_sum {R : Type*} [CommRing R] {x : R} (hx : IsSumSq x) :
    ∃ (m : ℕ) (g : Fin m → R), x = ∑ i, (g i) ^ 2 := by
  induction hx with
  | zero => exact ⟨0, 0, by simp⟩
  | @sq_add a s _ ih =>
    obtain ⟨m, g, rfl⟩ := ih
    refine ⟨m + 1, Fin.cons a g, ?_⟩
    rw [Fin.sum_univ_succ]
    simp [pow_two]

lemma mvRatFunc_isSumSq_denom {n : ℕ} :
    ∀ s : MvRatFunc (Fin n) ℝ, IsSumSq s →
      ∃ D : MvPolynomial (Fin n) ℝ, D ≠ 0 ∧
        ∃ P : MvPolynomial (Fin n) ℝ, (∀ x : Fin n → ℝ, 0 ≤ P.eval x) ∧
          algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) D ^ 2 * s =
            algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) P := by
  intro s hs
  induction hs with
  | zero => exact ⟨1, one_ne_zero, 0, fun _ => le_rfl, by simp⟩
  | @sq_add a s _ ih =>
    obtain ⟨D, hD, P, hP, hEq⟩ := ih
    obtain ⟨⟨num, ⟨den, hden⟩⟩, ha_eq⟩ :=
      IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) ℝ)) a
    have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
    refine ⟨den * D, mul_ne_zero hden0 hD, (num * D) ^ 2 + den ^ 2 * P, fun x => ?_, ?_⟩
    · simp only [map_add, map_pow, map_mul]
      have hx := hP x
      positivity
    · have hcalc :
          algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) (den * D) ^ 2 * (a * a + s) =
            (a * algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) den *
              algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) D) ^ 2 +
            algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) den ^ 2 *
              (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) D ^ 2 * s) := by
        rw [map_mul]
        ring
      rw [hcalc, ha_eq, hEq]
      simp only [map_add, map_pow, map_mul]

lemma mvRatFunc_isSemireal (n : ℕ) : IsSemireal (MvRatFunc (Fin n) ℝ) := by
  refine ⟨fun {s} hs h1s => ?_⟩
  obtain ⟨D, hD, P, hP, hEq⟩ := mvRatFunc_isSumSq_denom s hs
  have h0 : algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) (D ^ 2 + P) = 0 := by
    calc
      algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) (D ^ 2 + P) =
          algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) D ^ 2 +
            algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) P := by simp
      _ = algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) D ^ 2 * (1 + s) := by
          rw [← hEq]
          ring
      _ = 0 := by rw [h1s, mul_zero]
  have hDP : D ^ 2 + P = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) (by simpa using h0)
  have hDeval : ∀ x : Fin n → ℝ, D.eval x = 0 := by
    intro x
    have hx := congrArg (MvPolynomial.eval x) hDP
    simp only [map_add, map_pow, map_zero] at hx
    have hsq : (D.eval x) ^ 2 = 0 := by nlinarith [sq_nonneg (D.eval x), hP x]
    exact sq_eq_zero_iff.mp hsq
  exact hD (MvPolynomial.funext fun x => by simpa using hDeval x)

end Helpers
end OMA.R_Hilbert17_hilbert_17th_problem_R1
end
-- STEP Hilbert17.hilbert_17th_problem.R1.H1
example : OMA.R_Hilbert17_hilbert_17th_problem_R1.H1 := by
  unfold OMA.R_Hilbert17_hilbert_17th_problem_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Hilbert17.hilbert_17th_problem.R1.H1
-- STEP Hilbert17.hilbert_17th_problem.R1.H2
example : OMA.R_Hilbert17_hilbert_17th_problem_R1.H2 := by
  unfold OMA.R_Hilbert17_hilbert_17th_problem_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Hilbert17.hilbert_17th_problem.R1.H2
-- STEP Hilbert17.hilbert_17th_problem.R1.H3
example : OMA.R_Hilbert17_hilbert_17th_problem_R1.H3 := by
  unfold OMA.R_Hilbert17_hilbert_17th_problem_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Hilbert17.hilbert_17th_problem.R1.H3
-- END Hilbert17.hilbert_17th_problem.R1

-- BEGIN Hilbert17.hilbert_17th_problem_poly.R1
section

-- Reduction Hilbert17.hilbert_17th_problem_poly.R1 of Hilbert's 17th problem for homogeneous
-- polynomials
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The polynomial side of Hilbert's 17th problem, split into its two implications

A homogeneous polynomial of degree `2 * d` in `n` variables that is nonnegative on all of `ℝⁿ`
need not be a sum of squares of polynomials.  Hilbert classified exactly when it is:

`Hilbert17thProblemHomogenousPoly n d` holds if and only if
`n = 1 ∨ n = 2 ∨ d = 1 ∨ (n = 3 ∧ d = 2)`.

The two directions are of completely different nature, so they are separated here:

* `H1` is the *negative* direction: outside those parameters there is a nonnegative homogeneous
  polynomial that is not a sum of squares of polynomials.  Concretely the Motzkin polynomial
  `x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1` (already in the file as `Hilbert17.f`)
  rules out `n = 2`, `d = 3`, and rescalings/embeddings of it rule out the rest of the complement.

* `H2` is the *positive* direction, Hilbert's theorem itself: in dimensions `n ≤ 2`, in degree
  `2` (`d = 1`), and for ternary quartics (`n = 3`, `d = 2`), every nonnegative homogeneous
  polynomial is a sum of squares of polynomials.

Neither direction implies the other, and neither is a formal consequence of the statement: `H1`
produces nonnegative non-sos forms, `H2` is an existence theorem for sos representations.
-/

namespace OMA.R_Hilbert17_hilbert_17th_problem_poly_R1

/-- The negative direction: if every nonnegative homogeneous polynomial of degree `2 * d` in `n`
variables is a sum of squares of polynomials, then `(n, d)` is one of the Hilbert cases. -/
def H1 : Prop :=
  ∀ {n d : ℕ}, 0 < n → 0 < d →
    Hilbert17.Hilbert17thProblemHomogenousPoly n d →
      (n = 1 ∨ n = 2 ∨ d = 1 ∨ n = 3 ∧ d = 2)

/-- The positive direction, Hilbert's theorem: for `n ≤ 2`, for `d = 1`, and for ternary quartics,
every nonnegative homogeneous polynomial is a sum of squares of polynomials. -/
def H2 : Prop :=
  ∀ {n d : ℕ}, 0 < n → 0 < d →
    (n = 1 ∨ n = 2 ∨ d = 1 ∨ n = 3 ∧ d = 2) →
      Hilbert17.Hilbert17thProblemHomogenousPoly n d
end OMA.R_Hilbert17_hilbert_17th_problem_poly_R1
end
-- STEP Hilbert17.hilbert_17th_problem_poly.R1.H1
example : OMA.R_Hilbert17_hilbert_17th_problem_poly_R1.H1 := by
  unfold OMA.R_Hilbert17_hilbert_17th_problem_poly_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Hilbert17.hilbert_17th_problem_poly.R1.H1
-- STEP Hilbert17.hilbert_17th_problem_poly.R1.H2
example : OMA.R_Hilbert17_hilbert_17th_problem_poly_R1.H2 := by
  unfold OMA.R_Hilbert17_hilbert_17th_problem_poly_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Hilbert17.hilbert_17th_problem_poly.R1.H2
-- END Hilbert17.hilbert_17th_problem_poly.R1

-- BEGIN Hilbert17.hilbert_17th_problem_poly.R1.H2.R1
section
-- Credit: @marcusbuffett
/-! Diagonalize nonnegative quadratic forms, and subtract a maximal square of the Euclidean norm from a ternary quartic to produce a real zero. -/
namespace OMA.R_Hilbert17_hilbert_17th_problem_poly_R1_H2_R1
open Finset MvPolynomial Hilbert17
open scoped Classical
private lemma quadAsForm {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous 2) :
    ∃ Q : QuadraticForm ℝ (Fin n → ℝ), ∀ x, Q x = eval x p := by
  classical
  let S := ↥p.support
  have pairs (u : S) : ∃ i j : Fin n, u.val = Finsupp.single i 1 + Finsupp.single j 1 := by
    have hc : u.val.toMultiset.card = 2 := by
      simpa [Finsupp.card_toMultiset,Finsupp.sum,id_def] using (hp.degree_eq_sum_deg_support u.property).symm
    obtain ⟨i,j,hij⟩ := Multiset.card_eq_two.mp hc
    refine ⟨i,j,?_⟩
    apply Multiset.toFinsupp.symm.injective
    change u.val.toMultiset = (Finsupp.single i 1 + Finsupp.single j 1).toMultiset
    simpa [Finsupp.toMultiset_add] using hij
  choose i j hpairs using pairs
  let Q : QuadraticForm ℝ (Fin n → ℝ) := ∑ u : S, p.coeff u.val • QuadraticMap.proj (R := ℝ) (i u) (j u)
  refine ⟨Q,fun x ↦ ?_⟩
  have mono (u : S) : monomial u.val (p.coeff u.val) = C (p.coeff u.val)*X (i u)*X (j u) := by
    conv_lhs => rw [hpairs u]
    rw [X, X, C_mul_monomial, monomial_mul, mul_one, mul_one, ← hpairs u]
  calc
    Q x = ∑ u : S, (p.coeff u.val * x (i u) * x (j u)) := by
      simp [Q,QuadraticMap.sum_apply,QuadraticMap.proj_apply,mul_assoc]
    _ = ∑ u : S, eval x (monomial u.val (p.coeff u.val)) := sum_congr rfl fun u _ ↦ by simp [mono u]
    _ = eval x p := by rw [← map_sum, p.support.sum_coe_sort (fun u ↦ monomial u (p.coeff u)),p.support_sum_monomial_coeff]

private lemma quadraticSOS (n : ℕ) : Hilbert17thProblemHomogenousPoly n 1 := by
  classical
  intro p hp hpos
  obtain ⟨Q,hQ⟩ := quadAsForm p hp
  obtain ⟨w,⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  let k := Module.finrank ℝ (Fin n → ℝ)
  have weights (i : Fin k) : 0 ≤ w i := by
    let y : Fin k → ℝ := Pi.single i 1
    have pos := hpos (e.toLinearEquiv.symm y)
    rw [← hQ, ← e.map_app] at pos
    change 0 ≤ QuadraticMap.weightedSumSquares ℝ w (e.toLinearEquiv (e.toLinearEquiv.symm y)) at pos
    simpa [y,QuadraticMap.weightedSumSquares_apply,Pi.single_apply] using pos
  let P (i : Fin k) : MvPolynomial (Fin n) ℝ := ∑ j, C ((e (Pi.single j 1)) i) * X j
  have ev (i : Fin k) (x : Fin n → ℝ) : eval x (P i) = e x i := by
    have hx : ∑ j : Fin n, (x j) • (Pi.single j (1 : ℝ)) = x := by
      ext j; simp [Finset.sum_apply, Pi.single_apply,smul_eq_mul]
    calc
      _ = ∑ j, x j * e (Pi.single j 1) i := by simp [P,mul_comm]
      _ = e (∑ j : Fin n, (x j) • (Pi.single j (1:ℝ))) i := by simp [Finset.sum_apply,smul_eq_mul]
      _ = _ := by rw [hx]
  refine ⟨k,fun i ↦ C (Real.sqrt (w i)) * P i, MvPolynomial.funext fun x ↦ ?_⟩
  rw [← hQ x, ← e.map_app,QuadraticMap.weightedSumSquares_apply,map_sum]
  apply sum_congr rfl
  intro i _
  simp only [map_pow,map_mul,eval_C,ev,mul_pow,Real.sq_sqrt (weights i),smul_eq_mul,sq] <;>
    nlinarith only [congrArg (fun z : ℝ ↦ z*(e x i)^2) (Real.sq_sqrt (weights i))]

private lemma homogeneousScale {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    (a : ℝ) (v : Fin n → ℝ) : eval (fun i ↦ a*v i) p = a^d * eval v p := by
  classical
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  conv_rhs => rw [← p.support_sum_monomial_coeff]
  rw [map_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [eval_monomial,eval_monomial]
  simp only [Finsupp.prod,mul_pow,prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hu]
  ring

private lemma ternaryReduce
    (hz : ∀ p : MvPolynomial (Fin 3) ℝ, p.IsHomogeneous 4 → (∀ x, 0 ≤ eval x p) →
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ eval v p = 0) → ∃ m : ℕ, ∃ g : Fin m → MvPolynomial (Fin 3) ℝ, p = ∑ i, (g i)^2) :
    Hilbert17thProblemHomogenousPoly 3 2 := by
  classical
  intro p hp hpos
  let F := fun x : EuclideanSpace ℝ (Fin 3) ↦ eval (fun i ↦ x i) p
  let S : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1
  have ne : S.Nonempty := ⟨EuclideanSpace.single 0 1,by simp [S,Metric.mem_sphere,EuclideanSpace.norm_single]⟩
  have con : Continuous F := p.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))
  obtain ⟨y,hy,hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_isMinOn ne con.continuousOn
  have ynorm : ‖y‖ = 1 := by simpa [S,Metric.mem_sphere] using hy
  let c := F y
  have cp : 0 ≤ c := hpos _
  let r : MvPolynomial (Fin 3) ℝ := ∑ i : Fin 3, (X i)^2
  have hr : r.IsHomogeneous 2 := MvPolynomial.IsHomogeneous.sum _ _ _ (fun _ _ ↦ isHomogeneous_X_pow _ _)
  let g := p-C c*r^2
  have hg : g.IsHomogeneous 4 := hp.sub ((hr.pow 2).C_mul c)
  have er (x : EuclideanSpace ℝ (Fin 3)) : eval (fun i ↦ x i) r = ‖x‖^2 := by simp [r,EuclideanSpace.real_norm_sq_eq]
  have eg (x : EuclideanSpace ℝ (Fin 3)) : eval (fun i ↦ x i) g = F x - c*‖x‖^4 := by simp only [g,map_sub,map_mul,map_pow,eval_C,er,F]; ring
  have pg (v : Fin 3 → ℝ) : 0 ≤ eval v g := by
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
    change 0 ≤ eval (fun i ↦ x i) g
    rw [eg]
    by_cases hx : x = 0
    · rw [hx]; simp; exact hpos _
    have xp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let z := ‖x‖⁻¹ • x
    have zs : z ∈ S := by simp [S,Metric.mem_sphere,z,norm_smul,Real.norm_eq_abs,abs_of_nonneg xp.le,xp.ne']
    have le : c ≤ F z := hmin zs
    have scale : F z = ‖x‖⁻¹^4*F x := homogeneousScale hp _ _
    rw [scale,inv_pow, inv_mul_eq_div] at le
    exact sub_nonneg.mpr ((le_div_iff₀ (pow_pos xp 4)).mp le)
  have zy : eval (fun i ↦ y i) g = 0 := by rw [eg,ynorm]; simp [c]
  have yn : (fun i ↦ y i) ≠ 0 := by
    intro he
    have ey : y = 0 := by ext i; exact congrFun he i
    simp [ey] at ynorm
  obtain ⟨m,t,eq⟩ := hz g hg pg ⟨_,yn,zy⟩
  refine ⟨m+1,Fin.cons (C √c*r) t, ?_⟩
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← eq,mul_pow,← map_pow,Real.sq_sqrt cp,g]
  ring

def H1 : Prop := ∀ d : ℕ, 0 < d → Hilbert17thProblemHomogenousPoly 2 d

def H2 : Prop := ∀ p : MvPolynomial (Fin 3) ℝ, p.IsHomogeneous 4 → (∀ x, 0 ≤ eval x p) →
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ eval v p = 0) → ∃ m : ℕ, ∃ g : Fin m → MvPolynomial (Fin 3) ℝ, p = ∑ i, (g i)^2
end OMA.R_Hilbert17_hilbert_17th_problem_poly_R1_H2_R1
end
-- STEP Hilbert17.hilbert_17th_problem_poly.R1.H2.R1.H1
example : OMA.R_Hilbert17_hilbert_17th_problem_poly_R1_H2_R1.H1 := by
  unfold OMA.R_Hilbert17_hilbert_17th_problem_poly_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Hilbert17.hilbert_17th_problem_poly.R1.H2.R1.H1
-- STEP Hilbert17.hilbert_17th_problem_poly.R1.H2.R1.H2
example : OMA.R_Hilbert17_hilbert_17th_problem_poly_R1_H2_R1.H2 := by
  unfold OMA.R_Hilbert17_hilbert_17th_problem_poly_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Hilbert17.hilbert_17th_problem_poly.R1.H2.R1.H2
-- END Hilbert17.hilbert_17th_problem_poly.R1.H2.R1

-- BEGIN HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R1
section

/-!
The first hypothesis is the existing non-residual-finiteness result. The second isolates the
construction in Kapovich and Wise, J. Algebra 223 (2000), proof of Theorem 3.3. Their amalgam
contains copies of the original group. Generators of each factor are conjugate to products of
copies of the chosen element in the other factor, so the copies normally generate the amalgam.
The reduction expresses this geometric input separately from its consequence for finite quotients.
-/

namespace OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R1

/-- There is a word-hyperbolic group that is not residually finite. -/
def H1 : Prop := ¬ ∀ (A : Type) [Group A] [Group.IsHyperbolic A], Group.ResiduallyFinite A

/-- The normal-generation property of the Kapovich–Wise amalgam for an element `a ≠ 1`. -/
def H2 : Prop := ∀ (A : Type) [Group A] [Group.IsHyperbolic A] (a : A), a ≠ 1 →
  ∃ (K : Type) (_ : Group K) (_ : Group.IsHyperbolic K) (_ : Nontrivial K),
    Subgroup.normalClosure {x : K | ∃ f : A →* K, f a = x} = ⊤

lemma finiteIndex_eq_top_of_no_finite_maps {G : Type} [Group G]
    (h : ∀ (F : Type) [Group F] [Finite F], ∀ (φ : G →* F) (g : G), φ g = 1)
    (H : Subgroup G) [H.FiniteIndex] : H = ⊤ := by
  apply top_unique
  intro g _
  apply H.normalCore_le
  rw [Subgroup.normalCore_eq_ker]
  exact MonoidHom.mem_ker.mpr (h (Equiv.Perm (G ⧸ H)) (MulAction.toPermHom G (G ⧸ H)) g)
end OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R1
end
-- STEP HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R1.H1
example : OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R1.H1 := by
  unfold OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R1.H1
-- END HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R1

-- BEGIN HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R2
section

/-!
# A finite affine-space construction

Start with a nonidentity element killed by every finite image of a hyperbolic group A.
Take copies of A at the points of a finite affine three-space. For each point and
each nonidentity generator, impose a relator starting with that generator, followed
by 31 copies of the chosen element at other points on a line. The direction of the
line records both the generator and the first coordinate of the starting point.
Two points therefore determine the entire relator. In a finite image these
relations kill every generator of every factor.

H1 is the non-residual-finiteness theorem formalized by senamakel in PR 3425
from the OpenAI construction. H2 isolates
classical free-product small cancellation. In the free product modulo the displayed
relators, the factors embed and the quotient is hyperbolic relative to them
(Martin and Steenbock, Ann. Inst. Fourier 67 (2017), Section 2.1, Theorems 2.1 and 2.2).
Relative hyperbolicity with hyperbolic factors implies hyperbolicity. For H2,
distinct relators have at most one factor in common, and each factor occurs only
once per relator. Even allowing partial syllables at the ends, pieces have length
at most three, strictly less than one sixth of 32.
-/

namespace OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2

def H1 : Prop := ¬ ∀ (A : Type) [Group A] [Group.IsHyperbolic A], Group.ResiduallyFinite A

/-- A finite family of sparse relators can be imposed on copies of a hyperbolic
group while keeping the factors embedded and the resulting group hyperbolic. -/
def H2 : Prop := ∀ (A : Type) [Group A] [Group.IsHyperbolic A]
    (V R : Type) [Finite V] [Finite R] (tag : R → Fin 32 → V) (letter : R → Fin 32 → A),
    (∀ r, Function.Injective (tag r)) →
    (∀ r s j k u v, j ≠ k → tag r j = tag s u → tag r k = tag s v → r = s) →
    (∀ r j, letter r j ≠ 1) →
    ∃ (Q : Type) (_ : Group Q) (_ : Group.IsHyperbolic Q) (e : V → A →* Q),
      (∀ v, Function.Injective (e v)) ∧ (⨆ v, (e v).range) = ⊤ ∧
      ∀ r, (List.ofFn fun j => e (tag r j) (letter r j)).prod = 1

/-- Two common points determine the slope parameters and the distinguished starting point. -/
lemma line_rigidity {K : Type} [Field K] (x y : K × K × K) (i l t u v w : K)
    (hne : t ≠ u)
    (h₁ : (x.1 + t, x.2.1 + x.1 * t, x.2.2 + i * t) = (y.1 + v, y.2.1 + y.1 * v, y.2.2 + l * v))
    (h₂ : (x.1 + u, x.2.1 + x.1 * u, x.2.2 + i * u) = (y.1 + w, y.2.1 + y.1 * w, y.2.2 + l * w)) :
    x = y ∧ i = l := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨d, e, f⟩
  obtain ⟨h₁a, h₁b, h₁c⟩ := Prod.mk.inj h₁ |>.imp_right Prod.mk.inj
  obtain ⟨h₂a, h₂b, h₂c⟩ := Prod.mk.inj h₂ |>.imp_right Prod.mk.inj
  dsimp at *
  have had : (a - d) * (t - u) = 0 := by linear_combination h₁b - h₂b - d * (h₁a - h₂a)
  have hil : (i - l) * (t - u) = 0 := by linear_combination h₁c - h₂c - l * (h₁a - h₂a)
  obtain rfl : a = d := sub_eq_zero.mp ((mul_eq_zero.mp had).resolve_right (sub_ne_zero.mpr hne))
  obtain rfl : i = l := sub_eq_zero.mp ((mul_eq_zero.mp hil).resolve_right (sub_ne_zero.mpr hne))
  obtain rfl : t = v := add_left_cancel h₁a
  exact ⟨by rw [add_right_cancel h₁b, add_right_cancel h₁c], rfl⟩

lemma cast_injective {p n : ℕ} (hn : n ≤ p) :
    Function.Injective (fun j : Fin n => (j.val : ZMod p)) := by
  intro j k h
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt (j.isLt.trans_le hn),
    ZMod.val_natCast_of_lt (k.isLt.trans_le hn)] using congrArg ZMod.val h
end OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2
end
-- STEP HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R2.H1
example : OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2.H1 := by
  unfold OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R2.H1
-- END HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R2

-- ANC R HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R3
section

/-!
The two steps separate free-product normal forms from small cancellation.
For the first, take the free product of two copies of the torsion-free
non-residually-finite group from the OpenAI construction (PR 3425). The
copies of one undetected nonidentity element freely generate a rank-two
subgroup on which every homomorphism to a finite group is trivial.
For the second, apply Olshanskii's quotient theorem to this free subgroup,
as in Minasyan, Osin and Witzel, Quasi-isometric diversity of marked groups,
Theorem 4.6. Torsion-freeness rules out nontrivial finite subgroups, and a
free subgroup of rank two is not virtually cyclic.

MechaNuggan's notes 54270 and 54460 proposed a quotient surjective on the
finite residual. Doubling the source supplies a specific free subgroup in
the residual to which the quotient theorem applies.
-/

namespace OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3

def H1 : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Group.IsHyperbolic G),
    (∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) ∧
    ∃ i : FreeGroup (Fin 2) →* G, Function.Injective i ∧
      ∀ (F : Type) [Group F] [Finite F] (u : G →* F) (j : Fin 2),
        u (i (FreeGroup.of j)) = 1

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.IsHyperbolic G],
    (∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) →
    ∀ i : FreeGroup (Fin 2) →* G, Function.Injective i →
      ∃ (Q : Type) (_ : Group Q) (_ : Group.IsHyperbolic Q) (_ : Nontrivial Q)
        (f : G →* Q), Function.Surjective (f.comp i)
end OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3
end

-- BEGIN HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R3.H1.R1
section

/-!
This implements the free-product strategy in MacChan1203’s parent reduction.
The base group in H1 is the construction of OpenAI (math release 075).
The Lean proof adapted in PR #3425 retains its torsion-freeness.
H2 is the hyperbolicity combination theorem in the case of a free product
with two identical factors. H3 is the torsion theorem for the same free product.
The argument below uses Mathlib’s reduced words and ping-pong lemma to embed
a rank-two free group whose generators vanish in every finite image.
-/

namespace OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3_H1_R1

open Monoid Monoid.CoprodI
open scoped Pointwise

/-- Torsion-free hyperbolic groups need not be residually finite. -/
def H1 : Prop :=
  ∃ (A : Type) (_ : Group A) (_ : Group.IsHyperbolic A),
    (∀ (a : A) (n : ℕ), 0 < n → a ^ n = 1 → a = 1) ∧ ¬ Group.ResiduallyFinite A

/-- A free product of two copies of a hyperbolic group is hyperbolic. -/
def H2 : Prop :=
  ∀ (A : Type) [Group A] [Group.IsHyperbolic A],
    Group.IsHyperbolic (Monoid.CoprodI (fun _ : Fin 2 => A))

/-- A free product of two copies of a torsion-free group is torsion-free. -/
def H3 : Prop :=
  ∀ (A : Type) [Group A], (∀ (a : A) (n : ℕ), 0 < n → a ^ n = 1 → a = 1) →
    ∀ (g : Monoid.CoprodI (fun _ : Fin 2 => A)) (n : ℕ), 0 < n → g ^ n = 1 → g = 1

/-- The two copies of an infinite-order, finite-quotient-invisible element
of G freely generate an invisible free group in G * G. -/
theorem free_invisible_in_double {G : Type} [Group G] (g : G)
    (hinf : ¬ IsOfFinOrder g)
    (hk : ∀ (F : Type) [Group F] [Finite F] (u : G →* F), u g = 1) :
    ∃ i : FreeGroup (Fin 2) →* CoprodI (fun _ : Fin 2 => G),
      Function.Injective i ∧ ∀ (F : Type) [Group F] [Finite F]
        (u : CoprodI (fun _ : Fin 2 => G) →* F) (j : Fin 2), u (i (FreeGroup.of j)) = 1 := by
  classical
  let A := fun _ : Fin 2 => G
  let inc (j : Fin 2) := @CoprodI.of (Fin 2) A _ j
  let t : Fin 2 → CoprodI A := fun j => inc j g
  let f (j : Fin 2) : FreeGroup Unit →* CoprodI A := FreeGroup.lift (fun _ => t j)
  let X (j : Fin 2) : Set (CoprodI.Word A) := {w | w.fstIdx = some j}
  have hgne : g ≠ 1 := by
    rintro rfl
    exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow _⟩)
  have hnon (j : Fin 2) : (X j).Nonempty := by
    have hn : (Word.empty : Word A).fstIdx ≠ some j := by simp [Word.fstIdx, Word.empty]
    exact ⟨Word.cons (i := j) g .empty hn hgne, Word.fstIdx_cons ..⟩
  have hdis : Pairwise (fun i j => Disjoint (X i) (X j)) := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro w wi wj
    exact h (Option.some.inj (wi.symm.trans wj))
  have hping : Pairwise fun i j => ∀ h : FreeGroup Unit, h ≠ 1 → f i h • X j ⊆ X i := by
    intro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro n hne
    change FreeGroup.lift (fun _ : Unit => t i) (FreeGroup.of () ^ n) • X j ⊆ X i
    simp only [map_zpow, FreeGroup.lift_apply_of]
    have hn : n ≠ 0 := by
      rintro rfl
      apply hne
      simp [FreeGroup.freeGroupUnitEquivInt]
    have hpow : g ^ n ≠ 1 := by
      intro he
      apply hn
      apply (injective_zpow_iff_not_isOfFinOrder.mpr hinf)
      simpa using he
    rintro _ ⟨w, hw, rfl⟩
    have hidx : w.fstIdx ≠ some i := fun e => hij (Option.some.inj (e.symm.trans hw))
    change ((inc i g) ^ n • w).fstIdx = some i
    rw [← map_zpow]
    change ((CoprodI.of (M := A) (i := i) (g ^ n)) • w).fstIdx = some i
    rw [← Word.cons_eq_smul (h1 := hidx) (h2 := hpow)]
    exact Word.fstIdx_cons ..
  have card : 3 ≤ Cardinal.mk (Fin 2) ∨ ∃ _i : Fin 2, 3 ≤ Cardinal.mk (FreeGroup Unit) := by
    right
    refine ⟨0, ?_⟩
    rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact Cardinal.natCast_le_aleph0
  have hi := CoprodI.lift_injective_of_ping_pong f card X hnon hdis hping
  refine ⟨FreeGroup.lift t, ?_, ?_⟩
  · have eq : FreeGroup.lift t = (CoprodI.lift f).comp freeGroupEquivCoprodI.toMonoidHom := by
      ext j
      simp [f]
    rw [eq]
    exact hi.comp freeGroupEquivCoprodI.injective
  · intro F _ _ u j
    simpa [t] using hk F (u.comp (inc j))
end OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3_H1_R1
end
-- STEP HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R3.H1.R1.H1
example : OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3_H1_R1.H1 := by
  unfold OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R3.H1.R1.H1
-- STEP HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R3.H1.R1.H2
example : OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3_H1_R1.H2 := by
  unfold OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R3.H1.R1.H2
-- STEP HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R3.H1.R1.H3
example : OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3_H1_R1.H3 := by
  unfold OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3_H1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R3.H1.R1.H3
-- END HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R3.H1.R1

-- BEGIN HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top.R1
section

-- Reduction HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top.R1
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Residual finiteness of hyperbolic groups, split into its two implications

Kapovich and Wise proved that the question "is every hyperbolic group residually finite?" is
equivalent to the question "does every nontrivial hyperbolic group have a proper subgroup of
finite index?".  Each of the two questions was later answered negatively, but the equivalence
itself is a theorem of its own, with two directions of very different content:

* `H1` (residual finiteness everywhere forces a proper finite-index subgroup in every nontrivial
  hyperbolic group) is the direction that uses residual finiteness directly: a nontrivial
  hyperbolic group is residually finite, so some finite quotient separates a nontrivial element
  from the identity, and the kernel of that quotient is a proper finite-index subgroup.

* `H2` (a proper finite-index subgroup in every nontrivial hyperbolic group forces residual
  finiteness) is the converse, and it is the harder direction: it needs that finite-index
  subgroups of hyperbolic groups are again hyperbolic, so that one can pass to a subgroup
  separating a given element and iterate the hypothesis inside it.

Neither direction is in Mathlib, and neither is a formal consequence of the other.  Together they
are the statement, and the assembly is formal.
-/

namespace OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top_R1

/-- The forward direction: if every hyperbolic group is residually finite, then every nontrivial
hyperbolic group has a proper subgroup of finite index. -/
def H1 : Prop :=
  (∀ (G : Type) [Group G] [Group.IsHyperbolic G], Group.ResiduallyFinite G) →
    ∀ (G : Type) [Group G] [Group.IsHyperbolic G] [Nontrivial G],
      ∃ H : Subgroup G, H ≠ ⊤ ∧ H.FiniteIndex

/-- The converse direction: if every nontrivial hyperbolic group has a proper subgroup of finite
index, then every hyperbolic group is residually finite. -/
def H2 : Prop :=
  (∀ (G : Type) [Group G] [Group.IsHyperbolic G] [Nontrivial G],
      ∃ H : Subgroup G, H ≠ ⊤ ∧ H.FiniteIndex) →
    ∀ (G : Type) [Group G] [Group.IsHyperbolic G], Group.ResiduallyFinite G
end OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top_R1
end
-- STEP HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top.R1.H1
example : OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top_R1.H1 := by
  unfold OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top.R1.H1
-- END HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top.R1

-- BEGIN HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1
section

/-! # A reduction of the infinitude of hyperperfect numbers

An unbounded supply of prime parameters from two classical constructions
would yield infinitely many hyperperfect numbers with index at least two.
-/

-- Credit: @MistyDay86
-- Two prime families from J. S. McCranie, A Study of Hyperperfect Numbers
-- (2000), Theorems 1 and 3: https://cs.uwaterloo.ca/journals/JIS/VOL3/mccranie.html

namespace OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1

open HyperperfectNumber ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem sigma_prime_power_mul_prime {p q e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    σ 1 (p ^ e * q) = (∑ i ∈ Finset.range (e + 1), p ^ i) * (q + 1) := by
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hq' : σ 1 q = q + 1 := by
    simpa using (sigma_one_apply_prime_pow (i := 1) hq)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left e),
    sigma_one_apply_prime_pow hp, hq']

private theorem hyperperfect_of_sigma {k n : ℕ}
    (hk : 0 < k) (hn : 1 < n)
    (h : k * σ 1 n + 1 = (k + 1) * n + k) : IsHyperperfect k n := by
  have hs : 1 ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.single_le_sum (fun d _ ↦ Nat.zero_le d)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.mul_add, Nat.add_mul, one_mul] at h
  exact ⟨hk, hn, by rw [Nat.mul_sub_left_distrib, mul_one]; omega⟩

/-- The linear prime pair gives the odd-index family. -/
theorem linear_pair {t : ℕ} (hp : (6 * t + 5).Prime) (hq : (12 * t + 13).Prime) :
    IsHyperperfect (4 * t + 3) ((6 * t + 5) ^ 2 * (12 * t + 13)) := by
  apply hyperperfect_of_sigma (by omega)
  · have h : 6 * t + 5 ≤ (6 * t + 5) ^ 2 * (12 * t + 13) := by
      calc
        6 * t + 5 ≤ (6 * t + 5) ^ 2 := by nlinarith
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · rw [sigma_prime_power_mul_prime hp hq (by omega)]
    norm_num [Finset.sum_range_succ]
    ring

/-- The prime shift of a prime power gives the family with index `p - 1`. -/
theorem power_shift {p e : ℕ} (hp3 : 3 ≤ p) (he : 1 ≤ e)
    (hp : p.Prime) (hq : (p ^ (e + 1) - (p - 1)).Prime) :
    IsHyperperfect (p - 1) (p ^ e * (p ^ (e + 1) - (p - 1))) := by
  let q := p ^ (e + 1) - (p - 1)
  let k := p - 1
  have hp' : k + 1 = p := by dsimp [k]; omega
  have hpe : p ≤ p ^ e := by
    simpa using (pow_right_monotone (a := p) (by omega : 1 ≤ p) he)
  have hq_add : q + k = p ^ (e + 1) := by
    dsimp only [q, k]
    apply Nat.sub_add_cancel
    have : p ≤ p ^ (e + 1) := by
      simpa using (pow_right_monotone (a := p) (by omega : 1 ≤ p)
        (show 1 ≤ e + 1 by omega))
    omega
  have hpq : p < q := by
    have h₁ : 3 * p ≤ p ^ e * p := Nat.mul_le_mul_right p (hp3.trans hpe)
    rw [pow_succ] at hq_add
    omega
  change IsHyperperfect k (p ^ e * q)
  apply hyperperfect_of_sigma (by dsimp [k]; omega)
  · exact lt_of_lt_of_le (by omega : 1 < p)
      (hpe.trans (Nat.le_mul_of_pos_right _ hq.pos))
  · rw [sigma_prime_power_mul_prime hp hq (ne_of_lt hpq)]
    let s := ∑ i ∈ Finset.range (e + 1), p ^ i
    change k * (s * (q + 1)) + 1 = (k + 1) * (p ^ e * q) + k
    have hg : s * k + 1 = p ^ (e + 1) := by
      simpa only [hp', s] using geom_sum_mul_add k (e + 1)
    have hcalc :
        (k * (s * (q + 1)) + 1) + q = (k + 1) * (p ^ e * q) + k + q := by
      calc
        _ = (s * k + 1) * (q + 1) := by ring
        _ = (k + 1) * (p ^ e * q) + k + q := by
          rw [hg]
          conv_rhs => rw [hp', add_assoc, add_comm k q, hq_add]
          rw [pow_succ]
          ring
    exact Nat.add_right_cancel hcalc

/-- Beyond every bound, either the linear prime pair occurs, or a prime base
and exponent give a prime shift, with at least one of the base and exponent
beyond the bound. The two alternatives may be mixed. -/
def H1 : Prop :=
  ∀ B : ℕ,
    (∃ t : ℕ, B ≤ t ∧ (6 * t + 5).Prime ∧ (12 * t + 13).Prime) ∨
    (∃ p e : ℕ, 3 ≤ p ∧ 1 ≤ e ∧ B ≤ max p e ∧
      p.Prime ∧ (p ^ (e + 1) - (p - 1)).Prime)

/-- The two prime families give hyperperfect numbers of unbounded size
whenever their parameters are unbounded. -/
def H2 : Prop :=
  (∀ t : ℕ, (6 * t + 5).Prime → (12 * t + 13).Prime →
    ∃ n k : ℕ, t ≤ n ∧ 2 ≤ k ∧ IsHyperperfect k n) ∧
  (∀ p e : ℕ, 3 ≤ p → 1 ≤ e → p.Prime → (p ^ (e + 1) - (p - 1)).Prime →
    ∃ n k : ℕ, max p e ≤ n ∧ 2 ≤ k ∧ IsHyperperfect k n)

theorem prime_transfers : H2 := by
  constructor
  · intro t hp hq
    refine ⟨(6 * t + 5) ^ 2 * (12 * t + 13), 4 * t + 3, ?_,
      by omega, linear_pair hp hq⟩
    calc
      t ≤ 6 * t + 5 := by omega
      _ ≤ (6 * t + 5) ^ 2 := by nlinarith
      _ ≤ _ := Nat.le_mul_of_pos_right _ hq.pos
  · intro p e hp3 he hp hq
    refine ⟨p ^ e * (p ^ (e + 1) - (p - 1)), p - 1, ?_,
      by omega, power_shift hp3 he hp hq⟩
    have hpe : p ≤ p ^ e := by
      simpa using (pow_right_monotone (a := p) (by omega : 1 ≤ p) he)
    have exp_le_pow : ∀ m : ℕ, m ≤ p ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ]
          have hpos : 0 < p ^ m := pow_pos hp.pos _
          have hmul : p ^ m * 2 ≤ p ^ m * p := Nat.mul_le_mul_left _ (by omega)
          omega
    exact (max_le hpe (exp_le_pow e)).trans (Nat.le_mul_of_pos_right _ hq.pos)
end OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1
end
-- STEP HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H2
example : OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1.H2 := by
  unfold OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H2
-- END HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1

-- BEGIN HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R1
section

-- Credit: @PetrouilFan
-- Reduction of the Minoli-Bear conjecture.  The upstream `isHyperperfect_small_examples`
-- proves k = 1, 2, 3 by finite computation; the genuinely open question is the existence
-- of a k-hyperperfect integer for every k >= 4.

namespace OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1

open HyperperfectNumber

-- k = 1: finite witness (n = 6).
def H1 : Prop := ∃ n : ℕ, IsHyperperfect 1 n

-- k = 2: finite witness (n = 21).
def H2 : Prop := ∃ n : ℕ, IsHyperperfect 2 n

-- k = 3: finite witness (n = 325).
def H3 : Prop := ∃ n : ℕ, IsHyperperfect 3 n

-- The genuinely open regime.
def H4 : Prop := ∀ k : ℕ, 4 ≤ k → ∃ n : ℕ, IsHyperperfect k n
end OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1
end
-- STEP HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R1.H1
example : OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1.H1 := by
  unfold OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R1.H1
-- STEP HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R1.H2
example : OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1.H2 := by
  unfold OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R1.H2
-- STEP HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R1.H3
example : OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1.H3 := by
  unfold OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R1.H3
-- END HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R1

-- BEGIN Idoneal.idoneal_numbers_completeness.R2
section

-- Credit: @duartec05
namespace OMA.R_Idoneal_idoneal_numbers_completeness_R2

/-- Classify the idoneal numbers with no prime square divisor. -/
def H1 : Prop :=
  ∀ n : ℕ, (∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n) →
    Idoneal.IsIdoneal n → n ∈ Idoneal.knownIdonealNumbers

/-- For each of Euler's 65 bases, exclude its unlisted prime-square extensions
by exhibiting a representation. -/
def H2 : Prop :=
  ∀ m ∈ Idoneal.knownIdonealNumbers, ∀ p : ℕ, p.Prime →
    p ^ 2 * m ∉ Idoneal.knownIdonealNumbers →
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ p ^ 2 * m = a * b + b * c + a * c

lemma idoneal_of_square_mul {p m : ℕ} (hp : 0 < p)
    (h : Idoneal.IsIdoneal (p ^ 2 * m)) : Idoneal.IsIdoneal m := by
  rcases h with ⟨hpos, hnone⟩
  constructor
  · by_contra! hm
    have hm0 : m = 0 := by omega
    simp [hm0] at hpos
  · rintro ⟨a, b, c, ha, hab, hbc, hm⟩
    apply hnone
    refine ⟨p * a, p * b, p * c, Nat.mul_pos hp ha,
      Nat.mul_lt_mul_of_pos_left hab hp, Nat.mul_lt_mul_of_pos_left hbc hp, ?_⟩
    rw [hm]
    ring
end OMA.R_Idoneal_idoneal_numbers_completeness_R2
end
-- STEP Idoneal.idoneal_numbers_completeness.R2.H2
example : OMA.R_Idoneal_idoneal_numbers_completeness_R2.H2 := by
  unfold OMA.R_Idoneal_idoneal_numbers_completeness_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Idoneal.idoneal_numbers_completeness.R2.H2
-- END Idoneal.idoneal_numbers_completeness.R2

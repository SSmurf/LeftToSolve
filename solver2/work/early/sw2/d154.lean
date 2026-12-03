import Mathlib
import FormalConjectures.OEIS.«69191»
import FormalConjectures.OEIS.«69922»
import FormalConjectures.OEIS.«69923»
import FormalConjectures.OEIS.«7013»
import FormalConjectures.OEIS.«71524»
import FormalConjectures.OEIS.«7406»
import FormalConjectures.OEIS.«7468»
import FormalConjectures.OEIS.«78729»
import FormalConjectures.OEIS.«7918»
import FormalConjectures.OEIS.«80101»
import FormalConjectures.OEIS.«87207»
set_option maxHeartbeats 40000

-- BEGIN OeisA69191.conjecture_2.R1
section

/-! A reduction of Zhi-Wei Sun's conjecture on the eigenvalues of the prime sum matrix.
Changing the signs on odd coordinates identifies the reflected spectrum with that of a
single diagonal perturbation. Interlacing then orders the magnitudes once opposite roots
are excluded. -/
-- Credit: @marcusbuffett
namespace OMA.R_OeisA69191_conjecture_2_R1

open Matrix Polynomial OeisA69191
open scoped BigOperators

private def signAt {n : ℕ} (i : Fin n) : ℝ := if i.val % 2 = 0 then 1 else -1

private theorem sign_sq {n : ℕ} (i : Fin n) : signAt i * signAt i = 1 := by
  unfold signAt
  split <;> norm_num

private theorem conjugation {n : ℕ} (k : Fin n) (hk : k.val = 0) :
    primeMatrix ℝ n - Matrix.single k k 2 =
      diagonal signAt * (-primeMatrix ℝ n) * diagonal signAt := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.single_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.neg_apply, primeMatrix]
  by_cases h : k = i ∧ k = j
  · obtain ⟨rfl, rfl⟩ := h
    norm_num [hk, signAt]
  · have hij : i.val ≠ 0 ∨ j.val ≠ 0 := by
      by_contra! hh
      exact h ⟨Fin.ext (hk.trans hh.1.symm), Fin.ext (hk.trans hh.2.symm)⟩
    rw [if_neg h]
    by_cases hp : (i.val + j.val + 2).Prime
    · have hp' := hp.eq_two_or_odd
      simp only [if_pos hp, sub_zero, signAt]
      split <;> split <;> norm_num <;> omega
    · simp [hp]

private theorem conjugate_charpoly {n : ℕ} (k : Fin n) (hk : k.val = 0) :
    (primeMatrix ℝ n - Matrix.single k k 2).charpoly = (-primeMatrix ℝ n).charpoly := by
  rw [conjugation k hk, Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin n => signAt i * signAt i) = fun _ => 1 := funext sign_sq
  simp [h]

private def half {n : ℕ} (i : Fin n) : Fin n := ⟨i.val / 2, by omega⟩

private def zig {n : ℕ} (i : Fin n) : Fin n :=
  if i.val % 2 = 0 then half i else (half i).rev

private theorem zig_injective {n : ℕ} : Function.Injective (@zig n) := by
  intro i j h
  have h' := congrArg Fin.val h
  apply Fin.ext
  unfold zig at h'
  split at h' <;> split at h' <;> simp only [half, Fin.val_rev] at h' <;> omega

private theorem alternating {n : ℕ} (f : Fin n → ℝ) (hmono : Antitone f)
    (upper : ∀ i, -f (Fin.rev i) < f i)
    (lower : ∀ i j, i < j → f j < -f (Fin.rev i)) :
    StrictAnti (fun i : Fin n => (-1 : ℝ) ^ i.val * f (zig i)) ∧
    ∀ i : Fin n, 0 < (-1 : ℝ) ^ i.val * f (zig i) := by
  have valform (i : Fin n) : (-1 : ℝ) ^ i.val * f (zig i) =
      if i.val % 2 = 0 then f (half i) else -f (half i).rev := by
    rw [neg_one_pow_eq_pow_mod_two]
    by_cases h : i.val % 2 = 0
    · simp [zig, h]
    · have h' : i.val % 2 = 1 := by omega
      simp [zig, h']
  constructor
  · cases n with
    | zero => exact fun i => Fin.elim0 i
    | succ m =>
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      rw [valform, valform]
      by_cases h : i.val % 2 = 0
      · have hs : (i.val + 1) % 2 ≠ 0 := by omega
        have hh : half i.succ = half i.castSucc := by apply Fin.ext; simp only [half, Fin.val_succ, Fin.val_castSucc]; omega
        simpa [hs, h, hh] using upper (half i.castSucc)
      · have hs : (i.val + 1) % 2 = 0 := by omega
        have hh : half i.castSucc < half i.succ := by change i.val / 2 < (i.val + 1) / 2; omega
        simpa [hs, h] using lower _ _ hh
  · intro i
    rw [valform]
    split
    · have hh : half i ≤ (half i).rev := by
        change i.val / 2 ≤ n - (i.val / 2 + 1)
        omega
      have := hmono hh
      have := upper (half i)
      linarith
    · have hh : half i < (half i).rev := by
        change i.val / 2 < n - (i.val / 2 + 1)
        omega
      have := lower _ _ hh
      linarith

private theorem ordered {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ f : Fin n → ℝ, Antitone f ∧ A.charpoly = ∏ i, (X - C (f i)) ∧
      (-A).charpoly = ∏ i, (X - C (-f i)) := by
  let t : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let e : Fin n ≃ Fin n := t.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  let f : Fin n → ℝ := fun i => hA.eigenvalues₀ (t i)
  have he (i : Fin n) : hA.eigenvalues (e i) = f i := by simp [e, Matrix.IsHermitian.eigenvalues, f]
  refine ⟨f, fun _ _ h => hA.eigenvalues₀_antitone h, ?_, ?_⟩
  · rw [hA.charpoly_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [← Equiv.prod_comp e (fun i => X - C (hA.eigenvalues i))]
    simp [he]
  · have diag := hA.spectral_theorem
    have hn := congrArg Neg.neg diag
    rw [hn, ← map_neg, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp only [SetLike.coe_mem, Unitary.star_mul_self_of_mem, one_mul, RCLike.ofReal_real_eq_id, Function.id_comp]
    rw [Matrix.diagonal_neg, Matrix.charpoly_diagonal]
    rw [← Equiv.prod_comp e (fun i => X - C (-hA.eigenvalues i))]
    simp [he]

/-- The characteristic polynomial has no pair of opposite real roots, including zero. -/
def H1 : Prop := ∀ n : ℕ, 24 ≤ n → ∀ x : ℝ,
    (primeMatrix ℝ n).charpoly.IsRoot x → ¬ (primeMatrix ℝ n).charpoly.IsRoot (-x)

/-- Weak interlacing under a positive perturbation of a single diagonal entry. -/
def H2 : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsHermitian →
    ∀ (k : Fin n) (c : ℝ), 0 ≤ c → ∀ (f g : Fin n → ℝ), Antitone f → Antitone g →
    A.charpoly = ∏ i, (X - C (f i)) →
    (A - Matrix.single k k c).charpoly = ∏ i, (X - C (g i)) →
    (∀ i, g i ≤ f i) ∧ (∀ i j, i < j → f j ≤ g i)
end OMA.R_OeisA69191_conjecture_2_R1
end
-- STEP OeisA69191.conjecture_2.R1.H2
example : OMA.R_OeisA69191_conjecture_2_R1.H2 := by
  unfold OMA.R_OeisA69191_conjecture_2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA69191.conjecture_2.R1.H2
-- END OeisA69191.conjecture_2.R1

-- BEGIN OeisA69922.conjecture.R1
section

/-!
# OeisA69922.conjecture: split off the finite range

H1 is the conjecture for n ≤ 9, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 9.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA69922_conjecture_R1

/-- The finite range n ≤ 9. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 9 → 1 ≤ OeisA69922.a n

/-- The open part: n > 9. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 < n → 1 ≤ OeisA69922.a n
end OMA.R_OeisA69922_conjecture_R1
end
-- STEP OeisA69922.conjecture.R1.H1
example : OMA.R_OeisA69922_conjecture_R1.H1 := by
  unfold OMA.R_OeisA69922_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA69922.conjecture.R1.H1
-- END OeisA69922.conjecture.R1

-- BEGIN OeisA69923.conjecture.R1
section

-- Reduction OeisA69923.conjecture.R1 of Number of primes $p$ such that $2^n \le p \le 2^n + \mathrm{prime}(n)$
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Primes in the interval [2^n, 2^n + p_n]: the computed range and the open range

The theorem asks whether, for every `n > 0`, the interval `[2 ^ n, 2 ^ n + p_n]` contains at least
one prime, where `p_n` is the `n`-th prime. In the notation of the file that is `1 ≤ a n` for every
`n > 0`, `a n` being the number of primes in the interval.

The OEIS comment on A069923 records the range in which the answer is known: the claim is checked up
to `n = 250`. Above that nothing is known, and the interval is far too short for the prime number
theorem to say anything (its length is `p_n`, of order `n log n`, while the numbers involved have
`n log 2` digits), so the tail is the open part.

* `H1` (computed): at least one prime for every `1 ≤ n ≤ 250`. This is the finite verification
  reported in the OEIS entry. It is a bounded, decidable claim: each instance needs the primality of
  a handful of explicit numbers around `2 ^ n`, which is a finite check for each `n`.
* `H2`: the open part, at least one prime for every `n > 250`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split.
-/

namespace OMA.R_OeisA69923_conjecture_R1

/-- The part checked in the OEIS entry: `1 ≤ n ≤ 250`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 250 → 1 ≤ OeisA69923.a n

/-- The open part: `250 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 250 < n → 1 ≤ OeisA69923.a n
end OMA.R_OeisA69923_conjecture_R1
end
-- STEP OeisA69923.conjecture.R1.H1
example : OMA.R_OeisA69923_conjecture_R1.H1 := by
  unfold OMA.R_OeisA69923_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA69923.conjecture.R1.H1
-- END OeisA69923.conjecture.R1

-- BEGIN OeisA7013.conjecture.R1
section

-- Reduction OeisA7013.conjecture.R1 of the Catalan-Mersenne conjecture (A007013)
-- Credit: @marcusbuffett

/-!
# Catalan-Mersenne numbers: the five known primes, and the open rest

The sequence is `a 0 = 2`, `a (n + 1) = 2 ^ a n - 1`: `2, 3, 7, 127, 2^127 - 1, ...`. The
conjecture says every term is prime.

* `H1` (known): `a 0, ..., a 4` are prime. The only substantial case is
  `a 4 = 2^127 - 1 = 170141183460469231731687303715884105727`, proved prime by Lucas in 1876; it
  is certified by the Lucas-Lehmer test.
* `H2`: `a n` is prime for every `n ≥ 5`. This is open: `a 5 = 2^(2^127 - 1) - 1` is far beyond
  any known primality test, and no factor is known.
-/

namespace OMA.R_OeisA7013_conjecture_R1

/-- The first five Catalan-Mersenne numbers are prime. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 4 → (OeisA7013.a n).Prime

/-- The open part: the terms from `a 5` on. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → (OeisA7013.a n).Prime
end OMA.R_OeisA7013_conjecture_R1
end
-- STEP OeisA7013.conjecture.R1.H1
example : OMA.R_OeisA7013_conjecture_R1.H1 := by
  unfold OMA.R_OeisA7013_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA7013.conjecture.R1.H1
-- END OeisA7013.conjecture.R1

-- BEGIN OeisA71524.conjecture1.R1
section

/-! Parity block decompositions for both sizes in Sun’s determinant conjecture. -/

-- Credit: @Medrov
namespace OMA.R_OeisA71524_conjecture1_R1

open Matrix

private theorem blocks (m : ℕ) :
    |OeisA71524.a (2*m)| = Matrix.det (fun (i j : Fin m) => if ((2*i.val+1)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ^ 2 ∧
    |OeisA71524.a (2*m+1)| = Matrix.det (fun (i j : Fin m) => if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ^ 2 := by
  let entry (i j : ℕ) : ℤ := if (i^2 + j^2).Prime then 1 else 0
  have entry_comm (i j : ℕ) : entry i j = entry j i := by simp [entry, add_comm]
  have entry_zero_of_even {i j : ℕ} (h : Even (i^2+j^2)) (hlt : 2 < i^2+j^2) :
      entry i j = 0 := by
    apply if_neg
    intro hp
    have := hp.even_iff.mp h
    omega
  have even_even (i j : ℕ) : entry (2*i+2) (2*j+2) = 0 := by
    refine entry_zero_of_even ?_ ?_
    · exact ⟨2*i^2+4*i+2*j^2+4*j+4, by ring⟩
    · have h : 2 ≤ (2*i+2) := by omega
      have hsq := Nat.pow_le_pow_left h 2
      omega
  have odd_odd (i j : ℕ) : entry (2*i+3) (2*j+1) = 0 := by
    refine entry_zero_of_even ?_ ?_
    · exact ⟨2*i^2+6*i+2*j^2+2*j+5, by ring⟩
    · have h : 3 ≤ (2*i+3) := by omega
      have hsq := Nat.pow_le_pow_left h 2
      omega
  let interleave (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2*m) := {
    toFun
      | .inl i => ⟨2*i.val, by omega⟩
      | .inr i => ⟨2*i.val+1, by omega⟩
    invFun i := if i.val % 2 = 0 then .inl ⟨i.val/2, by omega⟩ else .inr ⟨i.val/2, by omega⟩
    left_inv s := by cases s with
      | inl i => simp
      | inr i => simp; apply Fin.ext; dsimp; omega
    right_inv i := by
      by_cases h : i.val % 2 = 0
      · simp only [if_pos h]; apply Fin.ext; dsimp; omega
      · simp only [if_neg h]; apply Fin.ext; dsimp; omega }
  let cross (m shift : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j =>
    entry (2*i.val + (2*shift+1)) (2*j.val+2)
  let raw (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => entry (i.val+1) (j.val+1)
  let surround (m : ℕ) : Fin m ⊕ (Fin 1 ⊕ Fin m) ≃ Option (Fin m ⊕ Fin m) := {
    toFun
      | .inl i => some (.inl i)
      | .inr (.inl _) => none
      | .inr (.inr j) => some (.inr j)
    invFun
      | none => .inr (.inl 0)
      | some (.inl i) => .inl i
      | some (.inr j) => .inr (.inr j)
    left_inv := by
      rintro (i | (j | k))
      · rfl
      · rw [Subsingleton.elim j 0]
      · rfl
    right_inv := by rintro (_ | (i | j)) <;> rfl }
  let around {m : ℕ} (e : Fin m ⊕ Fin m ≃ Fin (2*m)) :=
    ((surround m).trans e.optionCongr).trans (finSuccEquiv (2*m)).symm
  constructor
  ·
    let e := interleave m
    let f := (Equiv.sumComm (Fin m) (Fin m)).trans e
    let b := cross m 0
    let d : Matrix (Fin m) (Fin m) ℤ := fun i j => entry (2*i.val+1) (2*j.val+1)
    have hm : (raw (2*m)).submatrix e f = fromBlocks b d 0 b.transpose := by
      ext i j
      cases i with
      | inl i => cases j with
        | inl j => rfl
        | inr j => rfl
      | inr i => cases j with
        | inl j => exact even_even i.val j.val
        | inr j => exact entry_comm _ _
    change |(raw _).det| = b.det ^ 2
    rw [← abs_det_submatrix_equiv_equiv e f, hm, det_fromBlocks_zero₂₁, det_transpose,
      ← sq, abs_of_nonneg (sq_nonneg _)]
  ·
    let e := around ((Equiv.sumComm (Fin m) (Fin m)).trans (interleave m))
    let f := around (interleave m)
    let b := cross m 1
    let v : Matrix (Fin m) (Fin 1) ℤ := fun i _ => entry (2*i.val+2) 1
    let c : Matrix (Fin 1 ⊕ Fin m) (Fin m) ℤ := fun i j =>
      match i with
      | .inl _ => entry 1 (2*j.val+2)
      | .inr _ => 0
    have hm : (raw (2*m+1)).submatrix e f =
        fromBlocks b 0 c (fromBlocks 1 0 v b.transpose) := by
      ext i j
      rcases i with i | (i | i) <;> rcases j with j | (j | j)
      · rfl
      · exact odd_odd i.val 0
      · exact odd_odd i.val (j.val+1)
      · rfl
      · have : i = j := Subsingleton.elim _ _
        subst j
        change entry 1 1 = (1 : Matrix (Fin 1) (Fin 1) ℤ) i i
        simp [entry, Nat.prime_two]
      · exact (entry_comm _ _).trans (odd_odd j.val 0)
      · exact even_even i.val j.val
      · rfl
      · exact entry_comm _ _
    change |(raw _).det| = b.det ^ 2
    rw [← abs_det_submatrix_equiv_equiv e f, hm, det_fromBlocks_zero₁₂,
      det_fromBlocks_zero₁₂, det_one, one_mul, det_transpose, ← sq,
      abs_of_nonneg (sq_nonneg _)]

/-- The even orders use all odd indices up to 2m. -/
def H1 : Prop := ∀ m : ℕ, 201 ≤ m → Matrix.det (fun (i j : Fin m) => if ((2*i.val+1)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ≠ 0

/-- The odd orders use the odd indices 3 through 2m+1. -/
def H2 : Prop := ∀ m : ℕ, 201 ≤ m → Matrix.det (fun (i j : Fin m) => if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ≠ 0

/-- The finite initial range of Sun's original matrices. -/
def H3 : Prop := ∀ n : ℕ, 29 ≤ n → n ≤ 401 → OeisA71524.a n ≠ 0
end OMA.R_OeisA71524_conjecture1_R1
end
-- STEP OeisA71524.conjecture1.R1.H3
example : OMA.R_OeisA71524_conjecture1_R1.H3 := by
  unfold OMA.R_OeisA71524_conjecture1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA71524.conjecture1.R1.H3
-- END OeisA71524.conjecture1.R1

-- BEGIN OeisA7406.conjecture.R1
section

-- Reduction OeisA7406.conjecture.R1 of Wolstenholme numbers
-- Credit: @jagong-cmu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1: the prime case (a Wolstenholme-type congruence). H2: the composite case (gcd is 1).

namespace OMA.R_OeisA7406_conjecture_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n.Prime → Nat.gcd n (OeisA7406.a (n - 1)) = OeisA89026.a n

def H2 : Prop :=
  ∀ n : ℕ, 3 < n → ¬ n.Prime → Nat.gcd n (OeisA7406.a (n - 1)) = OeisA89026.a n
end OMA.R_OeisA7406_conjecture_R1
end
-- STEP OeisA7406.conjecture.R1.H1
example : OMA.R_OeisA7406_conjecture_R1.H1 := by
  unfold OMA.R_OeisA7406_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA7406.conjecture.R1.H1
-- END OeisA7406.conjecture.R1

-- BEGIN OeisA7468.conjecture.R1
section

-- Reduction OeisA7468.conjecture.R1 of Sum of next $n$ primes
-- Credit: @tatashbar
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` proves the witness direction outright: `a 38 = 207936 = 456 ^ 2`. The 38 primes
`p_704, ..., p_741` (5309 to 5641) are certified in the kernel: below `76 ^ 2 = 5776`, primality
is trial division by `d < 76`, proved equivalent to `Nat.Prime` through `Nat.prime_def_le_sqrt`.
`Nat.count` of that predicate is computed once up to 5309 (it is 703) and then on the window
5309 to 5641, using `Nat.count_add`.

The converse direction (only `n = 38` gives a square) is split into
* `H1`, a finite range: for `0 < n <= 100` a square value forces `n = 38` (checked numerically up
  to `n = 2000`; a computational step), and
* `H2`, the open tail: `a n` is never a square for `n > 100`.
-/

namespace OMA.R_OeisA7468_conjecture_R1

open OeisA7468

/-- Finite range: below 101, only `n = 38` gives a square. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 100 → IsSquare (a n) → n = 38

/-- The open tail: no square values beyond `n = 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ¬ IsSquare (a n)

/-- Trial division below 76 decides primality below `76 ^ 2`. -/
lemma prime_iff_small (n : ℕ) (hn : n < 5776) :
    Nat.Prime n ↔ (2 ≤ n ∧ ∀ d ∈ List.range 76, 2 ≤ d → d * d ≤ n → n % d ≠ 0) := by
  rw [Nat.prime_def_le_sqrt]
  apply and_congr_right
  intro _
  constructor
  · intro H d _ hd hdd hmod
    exact H d hd (Nat.le_sqrt.mpr hdd) (Nat.dvd_of_mod_eq_zero hmod)
  · intro H m hm hms hdvd
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    have hm76 : m < 76 := by
      by_contra hc
      push Not at hc
      have : 76 * 76 ≤ m * m := Nat.mul_le_mul hc hc
      omega
    exact H m (List.mem_range.mpr hm76) hm hmm (Nat.mod_eq_zero_of_dvd hdvd)

lemma count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (n : ℕ)
    (h : ∀ k < n, p k ↔ q k) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  exact Finset.filter_congr fun k hk => h k (Finset.mem_range.mp hk)

lemma count_base :
    Nat.count (fun n => 2 ≤ n ∧ ∀ d ∈ List.range 76, 2 ≤ d → d * d ≤ n → n % d ≠ 0) 5309
      = 703 := by
  decide +kernel

lemma window :
    ∀ i ∈ List.range 38,
      (2 ≤ 5309 + ([0, 14, 24, 38, 42, 72, 78, 84, 90, 98, 104, 108, 110, 122, 128, 132, 134,
        140, 162, 168, 170, 174, 192, 194, 198, 210, 212, 218, 222, 248, 254, 260, 264, 272,
        282, 314, 330, 332].getD i 0) ∧
        ∀ d ∈ List.range 76, 2 ≤ d →
          d * d ≤ 5309 + ([0, 14, 24, 38, 42, 72, 78, 84, 90, 98, 104, 108, 110, 122, 128, 132,
            134, 140, 162, 168, 170, 174, 192, 194, 198, 210, 212, 218, 222, 248, 254, 260, 264,
            272, 282, 314, 330, 332].getD i 0) →
          (5309 + ([0, 14, 24, 38, 42, 72, 78, 84, 90, 98, 104, 108, 110, 122, 128, 132, 134,
            140, 162, 168, 170, 174, 192, 194, 198, 210, 212, 218, 222, 248, 254, 260, 264, 272,
            282, 314, 330, 332].getD i 0)) % d ≠ 0) ∧
      Nat.count (fun k => 2 ≤ 5309 + k ∧ ∀ d ∈ List.range 76, 2 ≤ d → d * d ≤ 5309 + k →
          (5309 + k) % d ≠ 0)
        ([0, 14, 24, 38, 42, 72, 78, 84, 90, 98, 104, 108, 110, 122, 128, 132, 134, 140, 162,
          168, 170, 174, 192, 194, 198, 210, 212, 218, 222, 248, 254, 260, 264, 272, 282, 314,
          330, 332].getD i 0) = i := by
  decide +kernel

lemma nth_prime_window (i : ℕ) (hi : i < 38) :
    Nat.nth Nat.Prime (703 + i) = 5309 + ([0, 14, 24, 38, 42, 72, 78, 84, 90, 98, 104, 108, 110,
      122, 128, 132, 134, 140, 162, 168, 170, 174, 192, 194, 198, 210, 212, 218, 222, 248, 254,
      260, 264, 272, 282, 314, 330, 332].getD i 0) := by
  obtain ⟨hpr, hcnt⟩ := window i (List.mem_range.mpr hi)
  set g := [0, 14, 24, 38, 42, 72, 78, 84, 90, 98, 104, 108, 110, 122, 128, 132, 134, 140, 162,
    168, 170, 174, 192, 194, 198, 210, 212, 218, 222, 248, 254, 260, 264, 272, 282, 314, 330,
    332].getD i 0 with hg
  have hg333 : g ≤ 332 := by
    rw [hg]
    interval_cases i <;> decide
  have hprime : Nat.Prime (5309 + g) := (prime_iff_small _ (by omega)).mpr hpr
  have hcount : Nat.count Nat.Prime (5309 + g) = 703 + i := by
    have e1 : Nat.count Nat.Prime 5309 = 703 :=
      (count_congr_lt _ fun k _ => prime_iff_small k (by omega)).trans count_base
    have e2 : Nat.count (fun k => Nat.Prime (5309 + k)) g = i :=
      (count_congr_lt _ fun k hk => prime_iff_small (5309 + k) (by omega)).trans hcnt
    rw [Nat.count_add, e1, e2]
  rw [← hcount]
  exact Nat.nth_count hprime

lemma a_38 : a 38 = 207936 := by
  have h703 : 38 * (38 - 1) / 2 = 703 := by norm_num
  simp only [a, h703]
  rw [Finset.sum_congr rfl fun i hi => nth_prime_window i (Finset.mem_range.mp hi)]
  decide +kernel
end OMA.R_OeisA7468_conjecture_R1
end
-- STEP OeisA7468.conjecture.R1.H1
example : OMA.R_OeisA7468_conjecture_R1.H1 := by
  unfold OMA.R_OeisA7468_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA7468.conjecture.R1.H1
-- END OeisA7468.conjecture.R1

-- BEGIN OeisA78729.conjecture.R1
section

/-!
# A78729: the vanishing index and the open direction

`a n` is the least `k > 0` such that `(k+1)(k+2)⋯(k+n) + 1` is prime, or `0` if none exists.
The conjecture `a n = 0 ↔ n = 4` says the value vanishes only at `n = 4`.

`H1` is the finite direction: at `n = 4` the value is zero (the product is always the square
`(k^2 + 5k + 5)^2`, hence not prime).  This is the only index in the finite direction.

`H2` is the open direction: no other positive index has value zero.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA78729_conjecture_R1

/-- The finite direction: the single listed index has value zero. -/
def H1 : Prop :=
  ∀ n : ℕ, n = 4 → OeisA78729.a n = 0

/-- The open direction: value zero happens only at the single listed index. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → OeisA78729.a n = 0 → n = 4
end OMA.R_OeisA78729_conjecture_R1
end
-- STEP OeisA78729.conjecture.R1.H1
example : OMA.R_OeisA78729_conjecture_R1.H1 := by
  unfold OMA.R_OeisA78729_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA78729.conjecture.R1.H1
-- END OeisA78729.conjecture.R1

-- BEGIN OeisA7918.conjecture1.R1
section

-- Reduction OeisA7918.conjecture1.R1 of Least prime ≥ n — conjecture1
-- Credit: @mbilenko03

/-!
# Least prime `≥ n` as the start of the earliest `n`-term prime progression

Write `S n` for the set of first terms `p₀` of `n`-term arithmetic progressions of primes with
positive difference. The conjecture says `a n = sInf (S n)`.

* `H1` (elementary): every `p₀ ∈ S n` is at least `a n`. Indeed `p₀` is prime (the term `k = 0`),
  and if `p₀ < n` then the term `k = p₀` equals `p₀ * (1 + d)`, which is not prime; so
  `n ≤ p₀` and `a n ≤ p₀`.
* `H2` (open core): for every `n > 0` there is an `n`-term progression of primes with positive
  difference that starts at `a n`, the least prime `≥ n`. This follows from the prime
  `k`-tuples conjecture; the Green–Tao theorem does not fix the first term.

`main` combines the two with `csInf`.
-/

namespace OMA.R_OeisA7918_conjecture1_R1

open OeisA7918

/-- Elementary: a first term of an `n`-term prime progression with positive difference is at
least the least prime `≥ n`. -/
def H1 : Prop :=
  ∀ n p0 d : ℕ, 0 < n → isApOfNPrimes n p0 d → a n ≤ p0

/-- Open core: the least prime `≥ n` starts an `n`-term progression of primes with positive
difference. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ d : ℕ, isApOfNPrimes n (a n) d
end OMA.R_OeisA7918_conjecture1_R1
end
-- STEP OeisA7918.conjecture1.R1.H1
example : OMA.R_OeisA7918_conjecture1_R1.H1 := by
  unfold OMA.R_OeisA7918_conjecture1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA7918.conjecture1.R1.H1
-- END OeisA7918.conjecture1.R1

-- BEGIN OeisA7918.conjecture1.R2
section

/-! We verify a finite initial range and isolate the remaining estimate
on the least step passing a finite prime sieve. The elementary lower
bound follows Sloane's observation in A007918 and its earlier formalization
by @Raimo33, using the reduction by @mbilenko03. The initial positive
differences come from A061558 and Izykowski's 20-term record. -/

namespace PrimeProgressions

/-- Arbitrarily large steps which survive a sieve by all primes through B. -/
theorem local_sieve (p B T : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, T < t ∧ ∀ k : ℕ, 0 < k → k < p →
      B < p+k*(primorial (p-1)*t) ∧
      ∀ q : ℕ, q.Prime → q ≤ B → ¬ q ∣ p+k*(primorial (p-1)*t) := by
  let F := B.primesLE.erase p
  let M := ∏ q ∈ F, q
  have primes (q : ℕ) (hq : q ∈ F) : q.Prime :=
    (Nat.mem_primesLE.mp (Finset.mem_erase.mp hq).2).2
  have Mpos : 0 < M := Finset.prod_pos (fun q hq => (primes q hq).pos)
  have pM : ¬p ∣ M := by
    intro hd
    obtain ⟨q,hq,dvd⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
    exact (Finset.mem_erase.mp hq).1 (((primes q hq).dvd_iff_eq hp.ne_one).mp dvd)
  let z := T+B+1
  let t := M*(1+p*z)
  have pz : ¬p ∣ 1+p*z := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_right p z)).mpr h)
  have pt : ¬p ∣ t := fun h => (hp.dvd_mul.mp h).elim pM pz
  have pW : ¬p ∣ primorial (p-1) := by
    rw [hp.dvd_primorial_iff]
    have := hp.pos
    omega
  have zle : z ≤ t := (Nat.le_mul_of_pos_left z hp.pos).trans
    ((Nat.le_add_left (p*z) 1).trans (Nat.le_mul_of_pos_left _ Mpos))
  refine ⟨t,by dsimp [z] at zle; omega,?_⟩
  intro k hk hkp
  constructor
  · have Wt := Nat.le_mul_of_pos_left t (primorial_pos (p-1))
    have kt := Nat.le_mul_of_pos_left (primorial (p-1)*t) hk
    dsimp [z] at zle
    omega
  intro q hq hqB bad
  by_cases eqp : q = p
  · subst q
    have hprod := (Nat.dvd_add_iff_right (dvd_refl p)).mpr bad
    have kfree : ¬p ∣ k := fun h => (Nat.not_le.mpr hkp) (Nat.le_of_dvd hk h)
    exact (hp.dvd_mul.mp hprod).elim kfree (fun h => (hp.dvd_mul.mp h).elim pW pt)
  · have mem : q ∈ F := Finset.mem_erase.mpr ⟨eqp,Nat.mem_primesLE.mpr ⟨hqB,hq⟩⟩
    have hdM : q ∣ M := Finset.dvd_prod_of_mem (fun i : ℕ => i) mem
    have hdt : q ∣ t := dvd_mul_of_dvd_left hdM _
    have hprod := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdt (primorial (p-1))) k
    exact eqp ((hp.dvd_iff_eq hq.ne_one).mp ((Nat.dvd_add_iff_left hprod).mpr bad)).symm

/-- Every prime progression of length p beginning at p has all primes below p
in its step, while p itself cannot divide the step. -/
theorem necessary_step (p d : ℕ) (hp : p.Prime) (hd : 0 < d)
    (terms : ∀ k : ℕ, k < p → (p+k*d).Prime) :
    primorial (p-1) ∣ d ∧ ¬p ∣ d := by
  have small {q : ℕ} (hq : q.Prime) (hqp : q < p) : q ∣ d := by
    by_contra bad
    let : Fact (q.Prime) := ⟨hq⟩
    have nonzero : (d : ZMod q) ≠ 0 := fun h => bad ((ZMod.natCast_eq_zero_iff d q).mp h)
    let r : ZMod q := -(p : ZMod q)/d
    let k := r.val
    have hk : k < p := r.val_lt.trans hqp
    have congruence : q ∣ p+k*d := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [show (k : ZMod q) = r from ZMod.natCast_zmod_val r]
      dsimp [r]
      field_simp
      ring
    have eq := ((terms k hk).dvd_iff_eq hq.ne_one).mp congruence
    omega
  constructor
  · rw [primorial_eq_prod_primesLE]
    apply Finset.prod_dvd_of_isRelPrime
    · intro a ha b hb ne
      have hA := (Nat.mem_primesLE.mp ha).2
      have hB := (Nat.mem_primesLE.mp hb).2
      apply Nat.coprime_iff_isRelPrime.mp
      exact hA.coprime_iff_not_dvd.mpr (fun h => ne ((hB.dvd_iff_eq hA.ne_one).mp h).symm)
    · intro q hm
      obtain ⟨hle,hq⟩ := Nat.mem_primesLE.mp hm
      exact small hq (by have := hp.pos; omega)
  · intro bad
    have h := terms 1 hp.one_lt
    rw [one_mul] at h
    have eq := (h.dvd_iff_eq hp.ne_one).mp (dvd_add (dvd_refl p) bad)
    omega

end PrimeProgressions

namespace OMA.R_OeisA7918_conjecture1_R2

open OeisA7918

/-- The recorded progressions through length 20 start at the least possible prime. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 20 → ∃ d, isApOfNPrimes n (a n) d

/-- At some finite sieve depth, the last candidate in the least admissible
progression is below the square of the first possible unsieved factor. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 19 < p → ∃ B : ℕ,
    let W := primorial (p-1)
    let t := sInf {t : ℕ | 0 < t ∧ ∀ k, 0 < k → k < p →
      ∀ q : ℕ, q.Prime → q ≤ B → ¬q ∣ p+k*(W*t)}
    p+(p-1)*(W*t) < (B+1)^2
end OMA.R_OeisA7918_conjecture1_R2
end
-- STEP OeisA7918.conjecture1.R2.H1
example : OMA.R_OeisA7918_conjecture1_R2.H1 := by
  unfold OMA.R_OeisA7918_conjecture1_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA7918.conjecture1.R2.H1
-- END OeisA7918.conjecture1.R2

-- BEGIN OeisA80101.conjecture.R1
section

-- Reduction OeisA80101.conjecture.R1 of Number of prime powers strictly between the n-th prime and the (n+1)-th prime — conjecture
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Where the bound `a n ≤ 2` starts needing an argument

`a n` counts the prime powers strictly between the `n`-th and the `(n+1)`-th
prime, and the conjecture is that this never exceeds `2`.

The OEIS entry A080101 records the state of the computation: the maximum value of
the terms, through the `10 ^ 5`-th term, is `2` (Harvey P. Dale, Aug 24 2014), and
Gus Wiseman notes that this is conjectured to be the maximum. So the published
knowledge is a finite range and nothing about the tail.

The split below cuts the statement exactly where the published computation stops:

* `H1` is the published range: `a n ≤ 2` for `n ≤ 100000`. Every term there is
  covered by the entry's computation, and `a 0 = 0` is the one index outside the
  entry's offset, so this half is a finite check over the listed terms.
* `H2` is the open tail: `a n ≤ 2` for `n > 100000`. This contains all of the
  mathematical content: it says no run of three or more prime powers ever falls
  between two consecutive primes again, which needs a statement about gaps that
  contain several prime powers, not a computation.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `100000`.
-/

namespace OMA.R_OeisA80101_conjecture_R1

/-- The published range: the entry records that the maximum through the `10 ^ 5`-th
term is `2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 100000 → OeisA80101.a n ≤ 2

/-- The open tail: nothing is known past the computed range. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000 < n → OeisA80101.a n ≤ 2
end OMA.R_OeisA80101_conjecture_R1
end
-- STEP OeisA80101.conjecture.R1.H1
example : OMA.R_OeisA80101_conjecture_R1.H1 := by
  unfold OMA.R_OeisA80101_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA80101.conjecture.R1.H1
-- END OeisA80101.conjecture.R1

-- BEGIN OeisA87207.conjecture.R1
section

/-!
Karttunen's iteration encodes the prime support as a binary integer.
Every singleton support terminates. So does every two-prime support whose
prime indices differ by at most four, independently of both exponents and
of the position of the first prime. The remaining question needs only the
squarefree products of the other supports.
-/

namespace OMA.R_OeisA87207_conjecture_R1

open OeisA87207

def H1 : Prop := ∀ e c : ℕ, c ∈ ({1,2,3,5,9,17} : Finset ℕ) →
    ∃ k : ℕ, (a^[k]) (2^e*c) = 0

def H2 : Prop := ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → 2 ≤ s.card →
    (∀ p q, p < q → s = {p,q} → 4 < q.primeCounting - p.primeCounting) →
    ∃ k : ℕ, (a^[k]) (∏ p ∈ s, p) = 0

section

private theorem backwards {n : ℕ} (h : ∃ k : ℕ, (a^[k]) (a n) = 0) :
    ∃ k : ℕ, (a^[k]) n = 0 := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1, by simpa only [Function.iterate_succ_apply] using hk⟩

private theorem encode_pair {p q n : ℕ} (hpq : p < q) (hs : n.primeFactors = {p,q})
    (hg : q.primeCounting - p.primeCounting ≤ 4) (h : H1) :
    ∃ k : ℕ, (a^[k]) n = 0 := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (n:=n) (by simp [hs])
  have hlow : 1 ≤ p.primeCounting := by
    have hh := Nat.monotone_primeCounting hp.two_le
    exact hh
  have hmono := Nat.monotone_primeCounting hpq.le
  let g := q.primeCounting - p.primeCounting
  have hindex : q.primeCounting-1 = p.primeCounting-1 + g := by dsimp [g]; omega
  have hc : 1 + 2^g ∈ ({1,2,3,5,9,17} : Finset ℕ) := by
    have hg' : g ≤ 4 := hg
    interval_cases g <;> decide
  have he : a n = 2^(p.primeCounting-1)*(1+2^g) := by
    simp [a,Nat.support_factorization,hs,hpq.ne,hindex,pow_add,Nat.mul_add]
  apply backwards
  rw [he]
  exact h _ _ hc

private theorem radical_transfer {n : ℕ}
    (h : ∃ k : ℕ, (a^[k]) (∏ p ∈ n.primeFactors, p) = 0) :
    ∃ k : ℕ, (a^[k]) n = 0 := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero =>
    have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
      Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    change (∏ p ∈ n.primeFactors, p) = 0 at hk
    omega
  | succ k =>
    apply backwards
    use k
    simpa only [Function.iterate_succ_apply, a, Nat.support_factorization,
      Nat.primeFactors_prod_primeFactors] using hk

end
end OMA.R_OeisA87207_conjecture_R1
end
-- STEP OeisA87207.conjecture.R1.H1
example : OMA.R_OeisA87207_conjecture_R1.H1 := by
  unfold OMA.R_OeisA87207_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA87207.conjecture.R1.H1
-- END OeisA87207.conjecture.R1

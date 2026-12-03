import Mathlib
import FormalConjectures.OEIS.«217703»
import FormalConjectures.OEIS.«217785»
import FormalConjectures.OEIS.«218585»
import FormalConjectures.OEIS.«218656»
import FormalConjectures.OEIS.«224»
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
set_option maxHeartbeats 40000

-- BEGIN OeisA217703.conjecture_1.R1
section

-- Reduction OeisA217703.conjecture_1 of Recurrence $a(n+1) = 2n(n+1)a(n) - n^4 a(n-1)$ and associated polynomials
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for the irreducibility of `S_n`

Sun's conjecture (i) in A217703: the polynomial `S_n`, defined by `S_0 = 1`, `S_1 = x` and
`S_{n+1} = (x + 2 n (n+1)) S_n - n ^ 4 S_{n-1}`, is irreducible over `ℚ` for every `n >= 1`. Its
constant term is the sequence `a(n)` of A217703 (`a(0) = 1`, `a(1) = 0`, `a(2) = -1`,
`a(3) = -12`, `a(4) = -207`, ...), which I checked against the OEIS b-file, so the recurrence used
here is the one the entry means.

Unlike the prime-pattern conjectures, each `S_n` is an explicit polynomial, so for a fixed `n` the
statement is decidable by a finite computation: factor `S_n` over `ℚ` (degree `n`, integer
coefficients). I did this for every `n <= 100` and every factorisation came out with a single
irreducible factor; the cost grows quickly with `n` (degree `n`, coefficients of size about
`(n!)^2`), which is where the checked range ends. The companion conjectures (ii) and (iii) of the
same entry are already disproved, so this one is squarely open.

* `H1` (checked range): every `n` with `1 <= n <= 100` has `S_n` irreducible over `ℚ`. Finite: 100
  exact factorisations over `ℚ`.
* `H2` (the open tail): every `n > 100` has `S_n` irreducible over `ℚ`. This is the whole
  difficulty; nothing beyond the computation is known for general `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA217703_conjecture_1_R1

/-- The checked range: for every `n` with `1 <= n <= 100` the polynomial `S_n` is irreducible over
`ℚ` (exact factorisation over `ℚ` for all 100 polynomials). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))

/-- The open tail: for every `n > 100` the polynomial `S_n` is irreducible over `ℚ`. Nothing is
known here: the polynomials have degree `n` and coefficients of size about `(n!)^2`, so no
computation reaches all `n` and no general argument is known. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))
end OMA.R_OeisA217703_conjecture_1_R1
end
-- STEP OeisA217703.conjecture_1.R1.H1
example : OMA.R_OeisA217703_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA217703_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA217703.conjecture_1.R1.H1
-- END OeisA217703.conjecture_1.R1

-- BEGIN OeisA217785.conjecture_2.R1
section

/-!
Reduction OeisA217785.conjecture_2.R1 of Smallest integer s > n such that
1 + 2s + 3s^2 + ... + n s^{n-1} is prime, conjecture 2.

The target asks, for every n ≥ 2, for some m < 12 n² with a n = some m. The two stages are
independent:

* H1 is the transfer lemma through the `Option`/`sInf` encoding: once a witness s > n with
  `polyP n s` prime and s < 12 n² is given, the least such witness is at most s, so `a n` is
  `some m` with m < 12 n².
* H2 is the open arithmetic core: for every n ≥ 2 there is a prime value `polyP n s` with
  n < s < 12 n².

The main proof only passes the H2 witness to H1.
-/

namespace OMA.R_OeisA217785_conjecture_2_R1

open OeisA217785

/-- Transfer lemma: a witness s > n with `polyP n s` prime and s < 12 n² yields a value
m < 12 n² with `a n = some m`, via the least-witness `sInf`. -/
def H1 : Prop :=
  ∀ (n s : ℕ), 2 ≤ n → n < s → Nat.Prime (polyP n s) → s < 12 * n ^ 2 →
    ∃ m < 12 * n ^ 2, a n = some m

/-- Open arithmetic core: for every n ≥ 2, `polyP n s` is prime for some s with
n < s < 12 n². -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ Nat.Prime (polyP n s)
end OMA.R_OeisA217785_conjecture_2_R1
end
-- STEP OeisA217785.conjecture_2.R1.H1
example : OMA.R_OeisA217785_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA217785_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA217785.conjecture_2.R1.H1
-- END OeisA217785.conjecture_2.R1

-- BEGIN OeisA217785.conjecture_3.R1
section

-- Reduction OeisA217785.conjecture_3.R1 of Smallest integer $s > n$ such that $1 + 2s + 3s^2 + \dots + n s^{n-1}$ is prime — conjecture 3
-- Credit: @jagong-cmu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1: the case n + 2 prime. Then s_n(X + 1) is Eisenstein at p = n + 2, since its X^j coefficient is (j + 1) * C(n + 2, j + 2).
-- H2: the case n + 2 composite (the open part).

namespace OMA.R_OeisA217785_conjecture_3_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → (n + 2).Prime →
  Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217785.polyS n))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ¬ (n + 2).Prime →
  Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217785.polyS n))
end OMA.R_OeisA217785_conjecture_3_R1
end
-- STEP OeisA217785.conjecture_3.R1.H1
example : OMA.R_OeisA217785_conjecture_3_R1.H1 := by
  unfold OMA.R_OeisA217785_conjecture_3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA217785.conjecture_3.R1.H1
-- END OeisA217785.conjecture_3.R1

-- BEGIN OeisA217785.conjecture_3.R1.H2.R1
section

/-! Every complex root of the arithmetic-progression polynomial lies in the
open unit disk. Hence its only integral divisors with unit leading coefficient
are units. Its top two coefficients force coprimality of the leading
coefficients in any factorization. These facts leave the low-degree case
and the exclusion of coprime nonunit leading coefficients in higher degrees.
For the full reciprocal-polynomial theorem see TheSil/mse_3218248 on GitHub. -/
open Polynomial OeisA217785 Finset

namespace PolyDisk

lemma telescope (z : ℂ) (n : ℕ) :
    (1-z) * (∑ k ∈ range (n+1), ((k:ℂ)+1)*z^k) =
      (∑ k ∈ range (n+1), z^k) - ((n:ℂ)+1)*z^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (f := fun k => z^k), mul_add, ih]
    push_cast
    rw [pow_succ z (n+1)]
    ring

lemma disk {n : ℕ} {z : ℂ} (hz : eval₂ (Int.castRingHom ℂ) z (polyS n) = 0) : ‖z‖ < 1 := by
  have hS : ∑ k ∈ range (n+1), ((k:ℂ)+1)*z^k = 0 := by simpa [polyS,eval₂_finsetSum] using hz
  have ht := telescope z n
  rw [hS,mul_zero] at ht
  have he : (∑ k ∈ range (n+1), z^k) = ((n:ℂ)+1)*z^(n+1) := by linear_combination -ht
  have he' : (∑ k ∈ range (n+1), ((n:ℂ)+1-k)*z^k) =
      ((n:ℂ)+2)*((n:ℂ)+1)*z^(n+1) := by
    calc
      _ = ∑ k ∈ range (n+1), (((n:ℂ)+2)*z^k - ((k:ℂ)+1)*z^k) := by
        apply sum_congr rfl; intros; ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, hS, he]; ring
  by_contra! h
  let L := ‖z‖^(n+1)
  have Lpos : 0 < L := pow_pos (by linarith) _
  have hb : ‖∑ k ∈ range (n+1), ((n:ℂ)+1-k)*z^k‖ ≤ (n+1:ℝ)*((n+1:ℝ)*L) := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _k ∈ range (n+1), ((n:ℝ)+1)*L := by
        apply sum_le_sum
        intro k hk
        have kn := mem_range.mp hk
        have hk' : (k:ℝ) ≤ n+1 := by exact_mod_cast kn.le
        have hnorm : ‖(n:ℂ)+1-k‖ = (n:ℝ)+1-k := by
          rw [show (n:ℂ)+1-k = (((n:ℝ)+1-k : ℝ):ℂ) by push_cast; rfl]
          exact (Complex.norm_real _).trans (abs_of_nonneg (sub_nonneg.mpr hk'))
        rw [norm_mul, hnorm, norm_pow]
        exact mul_le_mul (by linarith) (pow_le_pow_right₀ h kn.le) (by positivity) (by positivity)
      _ = _ := by simp
  rw [he',norm_mul,norm_mul,norm_pow] at hb
  have hnorm (m : ℕ) : ‖(m:ℂ)‖ = m := by simp
  rw [show (n:ℂ)+2 = ((n+2:ℕ):ℂ) by push_cast; ring,
      show (n:ℂ)+1 = ((n+1:ℕ):ℂ) by push_cast; ring, hnorm, hnorm] at hb
  push_cast at hb
  change _ * L ≤ _ at hb
  nlinarith [mul_pos (show 0 < (n:ℝ)+1 by positivity) Lpos]
end PolyDisk

namespace PolyDisk

lemma prodNorm (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ < 1) :
    ‖s.prod‖ ≤ 1 ∧ (s ≠ 0 → ‖s.prod‖ < 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self ..)
    have hs := (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)).1
    rw [Multiset.prod_cons,norm_mul]
    have hp : ‖a‖ * ‖s.prod‖ < 1 := (mul_le_mul_of_nonneg_left hs (norm_nonneg a)).trans_lt (by simpa using ha)
    exact ⟨hp.le, fun _ => hp⟩

lemma eval_zero (n : ℕ) : eval 0 (polyS n) = 1 := by
  simp [polyS, eval_finsetSum, Finset.sum_range_succ']

lemma unit_of_unit_lead {n : ℕ} (g : Polynomial ℤ) (hd : g ∣ polyS n)
    (hu : IsUnit g.leadingCoeff) : IsUnit g := by
  have hconst : IsUnit (g.coeff 0) := by
    apply isUnit_of_dvd_one
    simpa [Polynomial.eval_zero, ← Polynomial.coeff_zero_eq_eval_zero] using
      (show (eval 0 g) ∣ 1 from (eval_zero n) ▸ eval_dvd (x := 0) hd)
  let G := g.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective (α := ℂ)
  have lead : G.leadingCoeff = (g.leadingCoeff:ℂ) := leadingCoeff_map_of_injective hinj g
  have coeff : G.coeff 0 = (g.coeff 0 : ℂ) := coeff_map ..
  have normUnit (v : ℤ) (h : IsUnit v) : ‖(v:ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp h with rfl | rfl <;> norm_num
  have hr (z : ℂ) (hz : z ∈ G.roots) : ‖z‖ < 1 := by
    apply disk (n := n)
    have hm : G ∣ (polyS n).map (Int.castRingHom ℂ) := (mapRingHom (Int.castRingHom ℂ)).map_dvd hd
    rw [← eval_map]
    exact (isRoot_of_mem_roots hz).dvd hm
  have hprod := congrArg (fun z : ℂ => ‖z‖) (IsAlgClosed.splits G).coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [coeff, normUnit _ hconst, norm_mul, norm_mul, norm_pow, lead, normUnit _ hu] at hprod
  simp only [norm_neg, norm_one, one_pow, one_mul] at hprod
  have he : G.roots = 0 := by
    by_contra ne
    exact (prodNorm _ hr).2 ne |>.ne hprod.symm
  have hdeg : g.natDegree = 0 := by
    have h := (IsAlgClosed.splits G).natDegree_eq_card_roots
    simpa [G, he, natDegree_map_eq_of_injective hinj] using (h.trans (by rw [he]; rfl))
  rw [eq_C_of_natDegree_eq_zero hdeg]
  exact isUnit_C.mpr hconst

end PolyDisk

namespace PolyDisk

lemma coeffs (n i : ℕ) : (polyS n).coeff i = if i ≤ n then (i:ℤ)+1 else 0 := by
  simp only [polyS, finsetSum_coeff, coeff_C_mul_X_pow]
  simp [Finset.mem_range]

lemma degreeS (n : ℕ) : (polyS n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (by simp [coeffs]; omega)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [coeffs, not_le.mpr hi]

lemma leadS (n : ℕ) : (polyS n).leadingCoeff = (n:ℤ)+1 := by
  simp [leadingCoeff,degreeS,coeffs]

end PolyDisk

namespace PolyDisk

lemma coprime_leads {n : ℕ} (hn : 1 ≤ n) {a b : Polynomial ℤ} (h : polyS n = a*b) :
    IsCoprime a.leadingCoeff b.leadingCoeff := by
  have top : a.leadingCoeff * b.leadingCoeff = (n:ℤ)+1 := by rw [← leadingCoeff_mul, ← h, leadS]
  have nxt := congrArg (fun f : Polynomial ℤ => f.reverse.coeff 1) h
  have nxtS : (polyS n).nextCoeff = (n:ℤ) := by
    rw [nextCoeff_of_natDegree_pos (by rw [degreeS]; omega : 0 < (polyS n).natDegree),
        degreeS, coeffs, if_pos (by omega)]
    omega
  simp only [reverse_mul_of_domain, mul_coeff_one, coeff_zero_reverse, coeff_one_reverse, nxtS] at nxt
  exact ⟨b.leadingCoeff - b.nextCoeff, -a.nextCoeff, by linear_combination top + nxt⟩

end PolyDisk

namespace OMA.R_OeisA217785_conjecture_3_R1_H2_R1

open PolyDisk

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ a : Polynomial ℤ,
  a ∣ polyS n → a.natDegree ≤ 1 → IsUnit a

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ¬ (n+2).Prime →
  ∀ a b : Polynomial ℤ, 2 ≤ a.natDegree → 2 ≤ b.natDegree →
  ¬ IsUnit a.leadingCoeff → ¬ IsUnit b.leadingCoeff →
  IsCoprime a.leadingCoeff b.leadingCoeff → polyS n ≠ a*b
end OMA.R_OeisA217785_conjecture_3_R1_H2_R1
end
-- STEP OeisA217785.conjecture_3.R1.H2.R1.H1
example : OMA.R_OeisA217785_conjecture_3_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA217785_conjecture_3_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA217785.conjecture_3.R1.H2.R1.H1
-- END OeisA217785.conjecture_3.R1.H2.R1

-- BEGIN OeisA217785.conjecture_4.R1
section

-- Reduction OeisA217785.conjecture_4.R1 of Primes of the form 1 + 2s + ... + n s^(n-1) — conjecture4
-- Credit: @Andyi955
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is an iff: `s_n` is reducible modulo every prime exactly when `n = 8k(k+1)`. The
-- forward direction (`8k(k+1)` forces reducibility at every prime) is a concrete algebraic
-- construction; the backward direction excludes every other `n` and needs a prime at which `s_n`
-- stays irreducible.

namespace OMA.R_OeisA217785_conjecture_4_R1

open OeisA217785

/-- Backward direction: if `n` is not of the form `8k(k+1)` with `k > 0`, then `s_n` is
irreducible modulo some prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ p : ℕ, p.Prime →
      ¬ Irreducible (Polynomial.map (Int.castRingHom (ZMod p)) (polyS n))) →
    ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)

/-- Forward direction: for `n = 8k(k+1)` with `k > 0`, the polynomial `s_n` is reducible modulo
every prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) →
    ∀ p : ℕ, p.Prime → ¬ Irreducible (Polynomial.map (Int.castRingHom (ZMod p)) (polyS n))
end OMA.R_OeisA217785_conjecture_4_R1
end
-- STEP OeisA217785.conjecture_4.R1.H2
example : OMA.R_OeisA217785_conjecture_4_R1.H2 := by
  unfold OMA.R_OeisA217785_conjecture_4_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA217785.conjecture_4.R1.H2
-- END OeisA217785.conjecture_4.R1

-- BEGIN OeisA218585.conjecture_1.R1
section

/-!
# OeisA218585.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 300, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 300.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA218585_conjecture_1_R1

/-- The finite range n ≤ 300. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≠ 8 → n ≤ 300 → 0 < OeisA218585.a n

/-- The open part: n > 300. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 0 < OeisA218585.a n
end OMA.R_OeisA218585_conjecture_1_R1
end
-- STEP OeisA218585.conjecture_1.R1.H1
example : OMA.R_OeisA218585_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA218585_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA218585.conjecture_1.R1.H1
-- END OeisA218585.conjecture_1.R1

-- BEGIN OeisA218585.conjecture_4.R1
section

/-!
# Second moments of Eisenstein prime coordinates

Recover the Cartesian projections from the norm and angle of a split prime.
Their sector averages give normalized second moments of 2/3 and 2/3 − √3/π.
-/

namespace OMA.R_OeisA218585_conjecture_4_R1

open OeisA218585 Real Filter MeasureTheory
open scoped BigOperators Topology

/-- The two searches in the upstream definitions recover the coordinates of
the same Eisenstein integer of norm p. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 → xp p ^ 2 + xp p * yp p + yp p ^ 2 = p

/-- The norm-weighted angular form of Hecke equidistribution for split primes,
in the fundamental sector from zero to π/6. -/
def H2 : Prop :=
  let z (p : ℕ) : ℂ := ⟨(xp p : ℝ) + (yp p : ℝ) / 2, √3 * (yp p : ℝ) / 2⟩
  let primes (N : ℕ) := (Finset.range N).filter fun p => p.Prime ∧ p % 3 = 1
  ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun N => (∑ p ∈ primes N, (p : ℝ) * f (z p).arg) / ∑ p ∈ primes N, (p : ℝ))
      atTop (𝓝 ((6 / π) * ∫ t in 0..π / 6, f t))

lemma projection_integral (a b : ℝ) :
    (∫ t in 0..π / 6, (a * cos t + b * sin t) ^ 2) =
      a ^ 2 * (√3 / 4 + π / 6) / 2 + (2 * a * b) / 8 +
      b ^ 2 * (π / 6 - √3 / 4) / 2 := by
  have split (t : ℝ) : (a * cos t + b * sin t) ^ 2 =
      (a ^ 2 * cos t ^ 2 + (2 * a * b) * (sin t * cos t)) + b ^ 2 * sin t ^ 2 := by ring
  simp_rw [split]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq,
      integral_sin_mul_cos₁, sin_zero, cos_zero, sin_pi_div_six, cos_pi_div_six]
    ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

lemma coordinate_moments (x y p : ℝ) (hp : x ^ 2 + x * y + y ^ 2 = p) :
    let z : ℂ := ⟨x + y / 2, √3 * y / 2⟩
    p * (1 * cos z.arg + (-(√3) / 3) * sin z.arg) ^ 2 = x ^ 2 ∧
    p * (0 * cos z.arg + (2 * √3 / 3) * sin z.arg) ^ 2 = y ^ 2 := by
  let z : ℂ := ⟨x + y / 2, √3 * y / 2⟩
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : ‖z‖ ^ 2 = p := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]
    linear_combination hp + (y ^ 2 / 4) * hs
  have hc : ‖z‖ * cos z.arg = x + y / 2 := Complex.norm_mul_cos_arg z
  have hi : ‖z‖ * sin z.arg = √3 * y / 2 := Complex.norm_mul_sin_arg z
  have proj (a b : ℝ) : p * (a * cos z.arg + b * sin z.arg) ^ 2 =
      (a * (x + y / 2) + b * (√3 * y / 2)) ^ 2 := by
    rw [← hn, ← mul_pow, ← hc, ← hi]
    ring
  constructor
  · rw [show _ = _ from proj 1 (-(√3) / 3)]
    congr 1
    linear_combination -(y / 6) * hs
  · rw [show _ = _ from proj 0 (2 * √3 / 3)]
    congr 1
    linear_combination (y / 3) * hs
end OMA.R_OeisA218585_conjecture_4_R1
end
-- STEP OeisA218585.conjecture_4.R1.H1
example : OMA.R_OeisA218585_conjecture_4_R1.H1 := by
  unfold OMA.R_OeisA218585_conjecture_4_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA218585.conjecture_4.R1.H1
-- END OeisA218585.conjecture_4.R1

-- ANC R OeisA218585.conjecture_4.R1.H2.R1
section

/-!
# Weighted angular equidistribution of split Eisenstein primes

Following Hecke's angular character method, test the fundamental sector against
the functions cos(6kθ). Dyadic prime counts control the change from counting
measure to norm weights. Chebyshev polynomials then give all continuous tests.

The arithmetic reference is E. Hecke, *Eine neue Art von Zetafunktionen und ihre
Beziehungen zur Verteilung der Primzahlen*, II, Math. Z. 6 (1920), 11–51.
-/

namespace OMA.R_OeisA218585_conjecture_4_R1_H2_R1

open OeisA218585 Real Filter MeasureTheory
open scoped Topology BigOperators

/-- Cancellation of the nonconstant angular Hecke characters, paired with their conjugates
and averaged over the split rational primes. -/
def H1 : Prop :=
  let z (p : ℕ) : ℂ := ⟨(xp p : ℝ) + (yp p : ℝ) / 2, √3 * (yp p : ℝ) / 2⟩
  let primes (N : ℕ) := (Finset.range N).filter fun p => p.Prime ∧ p % 3 = 1
  ∀ k : ℕ, k ≠ 0 → Tendsto (fun N =>
    (∑ p ∈ primes N, cos ((k : ℝ) * (6 * (z p).arg))) / (primes N).card) atTop (𝓝 0)

/-- A dyadic counting estimate for primes congruent to one modulo three.
The prime number theorem in this progression gives limiting proportion one half. -/
def H2 : Prop :=
  let primes (N : ℕ) := (Finset.range N).filter fun p => p.Prime ∧ p % 3 = 1
  ∀ᶠ N in atTop, (primes N).card ≤ 3 * ((primes N).filter fun p => N ≤ 2 * p).card

/-- Both coordinate searches take their values from representations of the same norm. -/
lemma ordinate_le_abscissa (p : ℕ) : yp p ≤ xp p := by
  let hasOrdinate (u : ℕ) := (List.range u).any fun v =>
    0 < v && u ^ 2 + u * v + v ^ 2 == p
  let hasAbscissa (v : ℕ) := 0 < v && (List.Ico (v + 1) p).any fun u =>
    u ^ 2 + u * v + v ^ 2 == p
  change ((List.range p).find? hasAbscissa).getD 0 ≤ ((List.range p).find? hasOrdinate).getD 0
  cases hy : (List.range p).find? hasAbscissa with
  | none => simp
  | some y =>
    obtain ⟨hypos, u, ⟨hyu, hup⟩, hu⟩ :
        0 < y ∧ ∃ u, (y + 1 ≤ u ∧ u < p) ∧ u ^ 2 + u * y + y ^ 2 = p := by
      simpa [hasAbscissa] using List.find?_some hy
    have hX : hasOrdinate u := by simpa [hasOrdinate] using
      (show ∃ v < u, 0 < v ∧ u ^ 2 + u * v + v ^ 2 = p from ⟨y, by omega, hypos, hu⟩)
    cases hx : (List.range p).find? hasOrdinate with
    | none => exact False.elim ((List.find?_eq_none.mp hx u (List.mem_range.mpr hup)) hX)
    | some x =>
      obtain ⟨v, hvx, _, hv⟩ : ∃ v < x, 0 < v ∧ x ^ 2 + x * v + v ^ 2 = p := by
        simpa [hasOrdinate] using List.find?_some hx
      change y ≤ x
      by_contra! h
      have hxu : x < u := by omega
      have hvy : v < y := by omega
      nlinarith [Nat.pow_lt_pow_left hxu (by decide : 2 ≠ 0),
        Nat.mul_le_mul hxu.le hvy.le, Nat.pow_le_pow_left hvy.le 2]

lemma sector_angle (p : ℕ) :
    (⟨(xp p : ℝ) + (yp p : ℝ) / 2, √3 * (yp p : ℝ) / 2⟩ : ℂ).arg ∈
      Set.Icc 0 (π / 6) := by
  let x : ℝ := xp p
  let y : ℝ := yp p
  let z : ℂ := ⟨x + y / 2, √3 * y / 2⟩
  change z.arg ∈ _
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hxy : y ≤ x := by dsimp [x, y]; exact_mod_cast ordinate_le_abscissa p
  have hx : 0 ≤ x := hy.trans hxy
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨Complex.arg_nonneg_iff.mpr (show 0 ≤ √3 * y / 2 by positivity), ?_⟩
  by_cases hz : z = 0
  · rw [hz, Complex.arg_zero]; positivity
  have hn := norm_pos_iff.mpr hz
  have hns : ‖z‖ ^ 2 = x ^ 2 + x * y + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]
    linear_combination (y ^ 2 / 4) * hs
  have bound : √3 * y ≤ ‖z‖ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x + 2 * y by positivity),
      show (√3 * y) ^ 2 = 3 * y ^ 2 by rw [mul_pow, hs]]
  rw [Complex.arg_of_re_nonneg (show 0 ≤ x + y / 2 by positivity),
      ← Real.arcsin_sin (x := π / 6) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      Real.sin_pi_div_six]
  apply Real.monotone_arcsin
  apply (div_le_iff₀ hn).mpr
  change √3 * y / 2 ≤ _
  linarith

lemma abel_identity (a : ℕ → ℝ) (N : ℕ) :
    ∑ p ∈ Finset.range N, (p : ℝ) * a p =
      N * (∑ p ∈ Finset.range N, a p) -
        ∑ j ∈ Finset.range N, ∑ p ∈ Finset.range (j + 1), a p := by
  induction N with
  | zero => simp
  | succ N ih => simp only [Finset.sum_range_succ, Nat.cast_succ, ih]; ring

/-- Transfer cancellation from counting measure to prime-norm weights by partial summation. -/
lemma transfer_weights (P : ℕ → Prop) [DecidablePred P] (a : ℕ → ℝ) (C : ℝ)
    (bound : ∀ᶠ (N : ℕ) in atTop,
      (N : ℝ) * ((Finset.range N).filter P).card ≤
        C * ∑ p ∈ (Finset.range N).filter P, (p : ℝ))
    (positive : ∀ᶠ N in atTop, 0 < ∑ p ∈ (Finset.range N).filter P, (p : ℝ))
    (cancel : Tendsto (fun N => (∑ p ∈ (Finset.range N).filter P, a p) /
        ((Finset.range N).filter P).card) atTop (𝓝 0)) :
    Tendsto (fun N => (∑ p ∈ (Finset.range N).filter P, (p : ℝ) * a p) /
        ∑ p ∈ (Finset.range N).filter P, (p : ℝ)) atTop (𝓝 0) := by
  let primes (n : ℕ) := (Finset.range n).filter P
  let A (n : ℕ) := ∑ p ∈ primes n, a p
  let count (n : ℕ) : ℝ := (primes n).card
  let mass (n : ℕ) := ∑ p ∈ primes n, (p : ℝ)
  let W (n : ℕ) := ∑ p ∈ primes n, (p : ℝ) * a p
  let r (n : ℕ) := |A n / count n|
  have hr : Tendsto r atTop (𝓝 0) := by simpa [r, A, count, primes] using cancel.abs
  have hshift : Tendsto (fun j => r (j + 1)) atTop (𝓝 0) :=
    hr.comp (tendsto_add_atTop_nat 1)
  let b (n : ℕ) := r n + (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, r (j + 1)
  have hb : Tendsto b atTop (𝓝 0) := by simpa [b] using hr.add hshift.cesaro
  have split (n : ℕ) : |A n| = r n * count n := by
    by_cases h : primes n = ∅
    · simp [r, A, count, h]
    have hn : count n ≠ 0 := by simp [count, h]
    rw [show r n = |A n| / count n by simp [r, abs_div, count]]
    exact (div_mul_cancel₀ _ hn).symm
  have mono_count : Monotone count := by
    intro m n h
    dsimp [count, primes]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter P (Finset.range_mono h))
  have abel (n : ℕ) : W n = n * A n - ∑ j ∈ Finset.range n, A (j + 1) := by
    simpa [W, A, primes, Finset.sum_filter, mul_ite] using
      abel_identity (fun p => if P p then a p else 0) n
  change Tendsto (fun n => W n / mass n) atTop (𝓝 0)
  apply squeeze_zero_norm' (a := fun n => b n * C) _ (by simpa using hb.mul_const C)
  filter_upwards [bound, positive, eventually_ge_atTop 1] with n hn hm hpos
  change (n : ℝ) * count n ≤ C * mass n at hn
  change 0 < mass n at hm
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hsum : |∑ j ∈ Finset.range n, A (j + 1)| ≤
      (∑ j ∈ Finset.range n, r (j + 1)) * count n := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j hj
    rw [split]
    exact mul_le_mul_of_nonneg_left (mono_count (Finset.mem_range.mp hj)) (abs_nonneg _)
  have hw : |W n| ≤ b n * ((n : ℝ) * count n) := calc
    |W n| ≤ |(n : ℝ) * A n| + |∑ j ∈ Finset.range n, A (j + 1)| := by
      rw [abel]; exact abs_sub _ _
    _ ≤ (n : ℝ) * (r n * count n) + (∑ j ∈ Finset.range n, r (j + 1)) * count n := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), split]; gcongr
    _ = b n * ((n : ℝ) * count n) := by dsimp [b]; field_simp
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  have hbpos : 0 ≤ b n := by dsimp [b, r]; positivity
  exact hw.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hn hbpos)

open Polynomial Polynomial.Chebyshev

/-- Finite cosine sums are uniformly dense on the fundamental sector. -/
lemma cosine_approximation (f : ℝ → ℝ) (hf : Continuous f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K : ℕ) (c : ℕ → ℝ), ∀ t ∈ Set.Icc 0 (π / 6),
      |(∑ k ∈ Finset.range K, c k * cos (k * (6 * t))) - f t| < δ := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun u => f (arccos u / 6)) (by fun_prop) δ hδ
  let K := p.natDegree + 1
  have hmem : p ∈ degreeLT ℝ K := by
    rw [mem_degreeLT]
    exact p.degree_le_natDegree.trans_lt (by dsimp [K]; exact_mod_cast Nat.lt_succ_self _)
  rw [← Sequence.span_degreeLT (chebyshevTsequence ℝ) (by simp),
    show Set.Iio K = (Finset.range K : Set ℕ) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨K, c, fun t ht => ?_⟩
  have h := hp (cos (6 * t)) (cos_mem_Icc _)
  rw [arccos_cos (by linarith [ht.1]) (by linarith [ht.2]),
    show 6 * t / 6 = t by ring, ← hc] at h
  simpa [eval_finsetSum, eval_smul, chebyshevTsequence, smul_eq_mul] using h

lemma integral_cosine_mode (k : ℕ) (hk : k ≠ 0) :
    (∫ t in 0..π / 6, cos (k * (6 * t))) = 0 := by
  have h : (k : ℝ) * 6 ≠ 0 := by positivity
  simp_rw [← mul_assoc]
  rw [intervalIntegral.integral_comp_mul_left _ h, integral_cos, mul_zero,
    show (k : ℝ) * 6 * (π / 6) = k * π by ring, Real.sin_nat_mul_pi, Real.sin_zero]
  simp

/-- A weighted Weyl criterion on the sector, using the real parts of the angular characters. -/
lemma sector_criterion (P : ℕ → Finset ℕ) (θ : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (hθ : ∀ p, θ p ∈ Set.Icc 0 (π / 6)) (hw : ∀ n p, 0 ≤ w n p)
    (hunit : ∀ᶠ n in atTop, ∑ p ∈ P n, w n p = 1)
    (modes : ∀ k : ℕ, k ≠ 0 → Tendsto
      (fun n => ∑ p ∈ P n, w n p * cos (k * (6 * θ p))) atTop (𝓝 0))
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∑ p ∈ P n, w n p * f (θ p)) atTop
      (𝓝 ((6 / π) * ∫ t in 0..π / 6, f t)) := by
  let M (n : ℕ) (g : ℝ → ℝ) := ∑ p ∈ P n, w n p * g (θ p)
  let J (g : ℝ → ℝ) := (6 / π) * ∫ t in 0..π / 6, g t
  let mode (k : ℕ) (t : ℝ) := cos ((k : ℝ) * (6 * t))
  have hmode (k : ℕ) : Tendsto (fun n => M n (mode k)) atTop (𝓝 (J (mode k))) := by
    by_cases hk : k = 0
    · subst k
      have one : J (mode 0) = 1 := by simp [J, mode]
      rw [one]
      apply tendsto_const_nhds.congr'
      filter_upwards [hunit] with n hn
      simpa [M, mode] using hn.symm
    · simpa [J, mode, integral_cosine_mode k hk] using modes k hk
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, c, happ⟩ := cosine_approximation f hf δ hδ
  let g (t : ℝ) := ∑ k ∈ Finset.range K, c k * mode k t
  have hg : Continuous g := by dsimp [g, mode]; fun_prop
  have rearrange (n : ℕ) : M n g = ∑ k ∈ Finset.range K, c k * M n (mode k) := by
    dsimp [M, g]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have integrate : J g = ∑ k ∈ Finset.range K, c k * J (mode k) := by
    dsimp [J, g]
    rw [intervalIntegral.integral_finsetSum (fun k _ =>
      (show Continuous (fun t => c k * mode k t) by dsimp [mode]; fun_prop).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hlim : Tendsto (fun n => M n g) atTop (𝓝 (J g)) := by
    simp_rw [rearrange, integrate]
    exact tendsto_finsetSum _ fun k _ => (hmode k).const_mul _
  have hi : |J g - J f| ≤ δ := by
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π / 6)
      (C := δ) (f := fun t => g t - f t) (by
        intro t ht
        rw [Set.uIoc_of_le (by positivity : 0 ≤ π / 6)] at ht
        exact (happ t ⟨ht.1.le, ht.2⟩).le)
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)] at hI
    dsimp [J]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 / π)]
    apply (mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ 6 / π)).trans
    rw [sub_zero, abs_of_pos (by positivity : 0 < π / 6)]
    apply le_of_eq
    field_simp
  filter_upwards [(Metric.tendsto_nhds.mp hlim) δ hδ, hunit] with n hn hu
  have he : |M n g - M n f| ≤ δ := calc
    _ = |∑ p ∈ P n, w n p * (g (θ p) - f (θ p))| := by simp [M, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ p ∈ P n, |w n p * (g (θ p) - f (θ p))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P n, w n p * δ := Finset.sum_le_sum fun p _ => by
      rw [abs_mul, abs_of_nonneg (hw n p)]
      exact mul_le_mul_of_nonneg_left (happ _ (hθ p)).le (hw n p)
    _ = δ := by rw [← Finset.sum_mul, hu, one_mul]
  change dist (M n f) (J f) < ε
  rw [Real.dist_eq] at hn ⊢
  have h₁ := abs_le.mp he
  have h₂ := abs_le.mp hi
  have h₃ := abs_lt.mp hn
  dsimp [δ] at *
  exact abs_lt.mpr ⟨by linarith, by linarith⟩
end OMA.R_OeisA218585_conjecture_4_R1_H2_R1
end

-- BEGIN OeisA218585.conjecture_4.R1.H2.R1.H1.R1
section

/-! We separate the boundary behavior of the angular Dirichlet series
from the real Tauberian theorem and the ordinary prime number theorem in
the progression one modulo three. Subtracting the two nonnegative
coefficient sequences gives the signed angular series. -/
namespace OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1
open Finset OeisA218585 Filter Real ArithmeticFunction
open scoped Topology

/-- Hecke's boundary theorem for the two nonnegative shifts of each angular mode. -/
def H1 : Prop :=
  let z (p : ℕ) : ℂ := ⟨(xp p : ℝ) + (yp p : ℝ) / 2, √3 * (yp p : ℝ) / 2⟩
  ∀ k : ℕ, k ≠ 0 → ∀ e : ℝ, |e| = 1 →
    let w (n : ℕ) := if n.Prime ∧ n%3=1 then cos ((k:ℝ)*(6*(z n).arg)) else 0
    ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧
      Set.EqOn G (fun s => LSeries (fun n => ((Λ n * (1+e*w n) : ℝ) : ℂ)) s -
        1/(s-1)) {s | 1 < s.re}

/-- A dominated form of the Wiener–Ikehara theorem for a pole with residue one. -/
def H2 : Prop := ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n ∧ f n ≤ 2*Λ n) →
  (∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧
    Set.EqOn G (fun s => LSeries (fun n => (f n : ℂ)) s - 1/(s-1)) {s | 1 < s.re}) →
  Tendsto (fun N : ℕ => (∑ n ∈ range N, f n)/N) atTop (𝓝 1)

/-- The ordinary prime number theorem and its theta form, with the same strict cutoff. -/
def H3 : Prop :=
  let P (N : ℕ) := (range N).filter fun p => p.Prime ∧ p%3=1
  Tendsto (fun N : ℕ => ((P N).card:ℝ)*Real.log N/N) atTop (𝓝 (1/2:ℝ)) ∧
  Tendsto (fun N : ℕ => (∑ p ∈ P N, Real.log p)/N) atTop (𝓝 (1/2:ℝ))
end OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1
end
-- STEP OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H2
example : OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H2
-- STEP OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H3
example : OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1.H3 := by
  unfold OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H3
-- END OeisA218585.conjecture_4.R1.H2.R1.H1.R1

-- BEGIN OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1
section

/-! For the incomplete Eisenstein Hecke L-function, the two conjugate
prime ideals above a split prime give twice the angular cosine. The
remaining prime-power terms converge uniformly on the closed half-plane. -/
namespace OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1_H1_R1

open OeisA218585 Real ArithmeticFunction
open scoped Classical

/-- Analyticity and nonvanishing of the incomplete Hecke L-function of
nonzero angular type, together with its logarithmic Euler expansion.
The factor at the ramified prime three is omitted. -/
def H1 : Prop :=
  let z (p : ℕ) : ℂ := ⟨(xp p : ℝ) + (yp p : ℝ) / 2, √3 * (yp p : ℝ) / 2⟩
  ∀ k : ℕ, k ≠ 0 → ∃ (L : ℂ → ℂ) (a : ℕ → ℂ),
    (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ L s ∧ L s ≠ 0) ∧
    (∀ n, ‖a n‖ ≤ Λ n) ∧
    (∀ p : ℕ, p.Prime → a p = ((Λ p * (if p%3=1 then cos ((k:ℝ)*(6*(z p).arg))
      else 0) : ℝ) : ℂ)) ∧
    ∀ s : ℂ, 1 < s.re → LSeries a s = -deriv L s / (2*L s)

/-- Absolute convergence on the closed boundary for the higher prime powers. -/
def H2 : Prop := ∀ b : ℕ → ℂ, (∀ p : ℕ, p.Prime → b p=0) → (∀ n, ‖b n‖ ≤ Λ n) →
  ContinuousOn (LSeries b) {s : ℂ | 1 ≤ s.re}

lemma dominated_series {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable a s := by
  apply Summable.of_norm_bounded (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  intro n
  apply LSeries.norm_term_le
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg] using ha n
end OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1_H1_R1
end
-- STEP OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H1
example : OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H1
-- STEP OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H2
example : OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H2
-- END OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1

-- BEGIN OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H1.R1
section

/-! The de la Vallée Poussin argument for Eisenstein angular characters.
The two angular frequencies k and 2k leave sufficient positivity to
exclude a zero on the boundary. Only the prime coefficients are needed
for this argument because higher prime powers converge there absolutely. -/
namespace OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1_H1_R1_H1_R1
open OeisA218585 Filter Real ArithmeticFunction
open scoped Topology Classical

/-- Continuation and the logarithmic derivative in the open half-plane. -/
def H1 : Prop := let z (p : ℕ) : ℂ := ⟨(xp p:ℝ)+(yp p:ℝ)/2,√3*(yp p:ℝ)/2⟩
  ∀ k : ℕ, k ≠ 0 → ∃ (L : ℂ → ℂ) (a : ℕ → ℂ),
    (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ L s) ∧ (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
    (∀ n, ‖a n‖ ≤ Λ n) ∧ (∀ p : ℕ, p.Prime → a p =
      ((Λ p*(if p%3 = 1 then cos ((k:ℝ)*(6*(z p).arg)) else 0):ℝ):ℂ)) ∧
    ∀ s : ℂ, 1 < s.re → LSeries a s = -deriv L s/(2*L s)

/-- The three-four-one trigonometric estimate for split prime coefficients.
The limiting lower bound is -3/2, so -7/4 leaves a fixed margin. -/
def H2 : Prop := ∀ (θ : ℕ → ℝ) (a b : ℕ → ℂ), (∀ n, ‖a n‖ ≤ Λ n) → (∀ n, ‖b n‖ ≤ Λ n) →
  (∀ p : ℕ, p.Prime → a p = ((Λ p*(if p%3 = 1 then cos (θ p) else 0):ℝ):ℂ)) →
  (∀ p : ℕ, p.Prime → b p = ((Λ p*(if p%3 = 1 then cos (2*θ p) else 0):ℝ):ℂ)) →
  ∀ t : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, -(7/4:ℝ) ≤ h *
    (4*(LSeries a ((⟨1,t⟩:ℂ)+h)).re + (LSeries b ((⟨1,2*t⟩:ℂ)+h)).re)

lemma horizontal_order {L : ℂ → ℂ} {a : ℕ → ℂ} {s : ℂ} (sr : s.re = 1)
    (an : AnalyticAt ℂ L s) (nz : ∀ z : ℂ, 1 < z.re → L z ≠ 0)
    (eq : ∀ z : ℂ, 1 < z.re → LSeries a z = -deriv L z/(2*L z)) :
    ∃ m : ℕ, (L s = 0 → 0 < m) ∧
      Tendsto (fun h : ℝ => h*(LSeries a (s+h)).re) (𝓝[>] 0) (𝓝 (-(m:ℝ)/2)) := by
  let z (h : ℝ) := s+(h:ℂ)
  have zl : Tendsto z (𝓝[>] 0) (𝓝 s) := by
    have hc : ContinuousAt (fun h : ℝ => s+(h:ℂ)) 0 := by fun_prop
    simpa [z] using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have half (h : ℝ) (hp : 0 < h) : 1 < (z h).re := by simp [z,sr,hp]
  have good : analyticOrderAt L s ≠ ⊤ := by
    intro top
    obtain ⟨h,zero,hp⟩ := ((zl.eventually (analyticOrderAt_eq_top.mp top)).and
      (self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h)).exists
    exact nz (z h) (half h hp) zero
  let m := analyticOrderNatAt L s
  obtain ⟨g,ga,gn,eg⟩ := (an.analyticOrderNatAt_eq_iff good).mp (rfl : analyticOrderNatAt L s = m)
  have prodEq : L =ᶠ[𝓝 s] (fun w => (w-s)^m*g w) := by
    filter_upwards [eg] with w hw
    simpa [m,smul_eq_mul] using hw
  refine ⟨m,?_,?_⟩
  · intro ls
    by_contra! bad
    have em : m = 0 := by omega
    have h := prodEq.self_of_nhds
    simp [ls,em] at h
    exact gn h.symm
  have hg : ContinuousAt (logDeriv g) s := ga.deriv.continuousAt.div ga.continuousAt gn
  have ht0 : Tendsto (fun h : ℝ => (h:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have li : Tendsto (fun h : ℝ => (m:ℂ)+(h:ℂ)*logDeriv g (z h)) (𝓝[>] 0) (𝓝 (m:ℂ)) := by
    simpa using (tendsto_const_nhds (x:=(m:ℂ))).add (ht0.mul (hg.tendsto.comp zl))
  have inC : Tendsto (fun h : ℝ => (h:ℂ)*LSeries a (z h)) (𝓝[>] 0) (𝓝 (-(m:ℂ)/2)) := by
    apply (li.neg.div_const 2).congr'
    filter_upwards [self_mem_nhdsWithin,zl.eventually prodEq,zl.eventually prodEq.deriv,
      zl.eventually ga.eventually_analyticAt,zl.eventually (ga.continuousAt.eventually_ne gn)] with h hp val der dg gne
    change 0 < h at hp
    have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have diff : z h-s ≠ 0 := by simpa [z] using hc
    have ld : logDeriv L (z h)= (m:ℂ)/(h:ℂ)+logDeriv g (z h) := by
      calc
        _ = logDeriv (fun w => (w-s)^m*g w) (z h) := by simp only [logDeriv_apply,der,val]
        _ = logDeriv (fun w : ℂ => (w-s)^m) (z h)+logDeriv g (z h) :=
          logDeriv_mul _ (pow_ne_zero _ diff) gne (by fun_prop) dg.differentiableAt
        _ = _ := by rw [logDeriv_fun_pow (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w-s) (z h)) m]
                    simp [logDeriv_apply,z,div_eq_mul_inv]
    change -((m:ℂ)+(h:ℂ)*logDeriv g (z h))/2 = (h:ℂ)*LSeries a (z h)
    rw [eq _ (half h hp)]
    have conv : -deriv L (z h)/(2*L (z h))= -logDeriv L (z h)/2 := by rw [logDeriv_apply]; ring
    rw [conv,ld]
    field_simp
    <;> ring
  simpa [Function.comp_def,z,Complex.mul_re,Complex.div_ofNat_re] using (Complex.continuous_re.continuousAt.tendsto.comp inC)
end OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1_H1_R1_H1_R1
end
-- STEP OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1
example : OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1
-- STEP OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2
example : OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_OeisA218585_conjecture_4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2
-- END OeisA218585.conjecture_4.R1.H2.R1.H1.R1.H1.R1.H1.R1

-- BEGIN OeisA218656.conjecture_1.R1
section

/-!
# OeisA218656.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 60, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 60.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA218656_conjecture_1_R1

/-- The finite range n ≤ 60. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 60 → 0 < OeisA218656.a n

/-- The open part: n > 60. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n → 0 < OeisA218656.a n
end OMA.R_OeisA218656_conjecture_1_R1
end
-- STEP OeisA218656.conjecture_1.R1.H1
example : OMA.R_OeisA218656_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA218656_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA218656.conjecture_1.R1.H1
-- END OeisA218656.conjecture_1.R1

-- BEGIN OeisA224.conjecture.R1
section

-- Reduction OeisA224.conjecture.R1 of Number of squares $\bmod n$
-- Credit: @BetAdmin237
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Target (Ordowski, 2017): for n > 1, n is an odd prime iff n^2 = 1 mod a(n)(a(n)-1),
-- where a(n) = A000224(n) is the number of squares mod n.
--
-- What this file proves outright:
--  * the forward direction: a(p) = (p+1)/2 for every odd prime p (lemma card_squares_prime),
--    so a(p)(a(p)-1) = (p^2-1)/4 divides p^2-1;
--  * every even n >= 2 fails the congruence: a(n) >= 2, so a(n)(a(n)-1) is even,
--    while n^2 - 1 is odd (this also handles n = 2).
-- What remains open is the converse for odd composite n, split by the shape of n:
--  H1: odd prime powers p^k with k >= 2 (a(p^k) has an explicit closed form, so this is
--      a concrete divisibility question);
--  H2: odd n > 1 that are not prime powers (where a(n) is multiplicative over the
--      prime-power factors of n).

namespace OMA.R_OeisA224_conjecture_R1

open OeisA224

def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → p ≠ 2 → 2 ≤ k →
    ¬ (p ^ k) ^ 2 ≡ 1 [MOD OeisA224.a (p ^ k) * (OeisA224.a (p ^ k) - 1)]

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ IsPrimePow n →
    ¬ n ^ 2 ≡ 1 [MOD OeisA224.a n * (OeisA224.a n - 1)]

lemma two_le_a (n : ℕ) (hn : 2 ≤ n) : 2 ≤ OeisA224.a n := by
  unfold OeisA224.a
  rw [if_neg (by omega)]
  have h0 : 0 ∈ (Finset.range n).image (fun k : ℕ => k ^ 2 % n) :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have h1 : 1 ∈ (Finset.range n).image (fun k : ℕ => k ^ 2 % n) :=
    Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by
      simp only [one_pow]; exact Nat.mod_eq_of_lt (by omega)⟩
  have hsub : ({0, 1} : Finset ℕ) ⊆ (Finset.range n).image (fun k : ℕ => k ^ 2 % n) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact h1
  have := Finset.card_le_card hsub
  simpa using this

lemma even_fails (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    ¬ n ^ 2 ≡ 1 [MOD OeisA224.a n * (OeisA224.a n - 1)] := by
  intro h
  have h2 : 2 ∣ OeisA224.a n * (OeisA224.a n - 1) := by
    have := Nat.even_mul_pred_self (OeisA224.a n)
    exact even_iff_two_dvd.mp this
  have h' : n ^ 2 ≡ 1 [MOD 2] := Nat.ModEq.of_dvd h2 h
  obtain ⟨r, rfl⟩ := he
  unfold Nat.ModEq at h'
  have : (r + r) ^ 2 % 2 = 0 := by
    have : (r + r) ^ 2 = 2 * (2 * r * r) := by ring
    rw [this]; simp
  omega

lemma card_squares_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    OeisA224.a p = (p + 1) / 2 := by
  have := Fact.mk hp
  have hp3 : 3 ≤ p := by
    have := hp.two_le; rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact ⟨p / 2, by omega⟩
  unfold OeisA224.a
  rw [if_neg (by omega)]
  have key : ∀ x y : ℕ, x ^ 2 % p = y ^ 2 % p ↔ ((x : ZMod p)) ^ 2 = ((y : ZMod p)) ^ 2 := by
    intro x y
    rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
    push_cast; rfl
  have himg : (Finset.range p).image (fun k : ℕ => k ^ 2 % p) =
      (Finset.range (m + 1)).image (fun k : ℕ => k ^ 2 % p) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hk
      by_cases hkm : k ≤ m
      · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      · refine Finset.mem_image.mpr ⟨p - k, Finset.mem_range.mpr (by omega), ?_⟩
        rw [key]
        rw [Nat.cast_sub hk.le, ZMod.natCast_self]
        ring
    · apply Finset.image_subset_image
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
  rw [himg, Finset.card_image_of_injOn, Finset.card_range]
  · omega
  · intro x hx y hy hxy
    simp only [Finset.coe_range, Set.mem_Iio] at hx hy
    have h := (key x y).mp hxy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · have := (ZMod.natCast_eq_natCast_iff' x y p).mp h
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    · have h' : ((x + y : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
        push_cast; rw [h]; ring
      have := (ZMod.natCast_eq_natCast_iff' (x + y) 0 p).mp h'
      rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at this
      omega

lemma prime_holds (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    p ^ 2 ≡ 1 [MOD OeisA224.a p * (OeisA224.a p - 1)] := by
  rw [card_squares_prime p hp hp2]
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact ⟨p / 2, by omega⟩
  subst hm
  have e1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [e1, Nat.add_sub_cancel]
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (by nlinarith)]
  refine ⟨4, ?_⟩
  have : (2 * m + 1) ^ 2 = 4 * ((m + 1) * m) + 1 := by ring
  rw [this, Nat.add_sub_cancel]
  ring
end OMA.R_OeisA224_conjecture_R1
end
-- STEP OeisA224.conjecture.R1.H1
example : OMA.R_OeisA224_conjecture_R1.H1 := by
  unfold OMA.R_OeisA224_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA224.conjecture.R1.H1
-- END OeisA224.conjecture.R1

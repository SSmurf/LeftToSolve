import Mathlib
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option maxHeartbeats 40000

-- ANC S oeis-a001013
section

/-!
# A001013: Jordan–Pólya numbers

Source: https://oeis.org/A001013
Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Jordan–Pólya numbers are the products of factorials (A001013). A034878 lists the `k` such that
`k!` is a product of smaller factorials. OEIS conjecture: except for the numbers `2`, `9` and
`10`, the two sequences are the same.

## Encoding

* Factors `0! = 1! = 1` are irrelevant, so products range over multisets of integers `≥ 2`
  (the empty product `1` is a Jordan–Pólya number).
* `k` is in A034878 if `k! = ∏ j!` for a multiset of integers `j` with `2 ≤ j < k`.
* The exceptions: `2` is Jordan–Pólya but `2! = 2` is not a product of smaller factorials
  `≥ 2!`; `9! = 7!·3!·3!·2!` and `10! = 7!·6!` while `9, 10` are not products of factorials.
  The statement is about `k ≥ 1`: `k ∉ {2, 9, 10}` implies (`k` Jordan–Pólya iff `k ∈ A034878`).
  The value `k = 1` (`1! = ` empty product) is in both sequences under this encoding.
-/

namespace OMA.S_oeis_a001013

/-- `n` is a product of factorials of integers `≥ 2`. -/
def IsJordanPolya (n : ℕ) : Prop :=
  ∃ s : Multiset ℕ, (∀ j ∈ s, 2 ≤ j) ∧ (s.map Nat.factorial).prod = n

/-- `k!` is a product of factorials of integers `j` with `2 ≤ j < k` (A034878). -/
def FactorialOfSmaller (k : ℕ) : Prop :=
  ∃ s : Multiset ℕ, (∀ j ∈ s, 2 ≤ j ∧ j < k) ∧ (s.map Nat.factorial).prod = k.factorial

theorem main :
    ∀ k : ℕ, 1 ≤ k → k ∉ ({2, 9, 10} : Set ℕ) → (IsJordanPolya k ↔ FactorialOfSmaller k) := by
  sorry

end OMA.S_oeis_a001013


end

-- BEGIN oeis-a001013.R1
section

/-! Appending (k-1)! to a factorial product for k gives a decomposition of k!.
A prime k cannot occur on the decomposition side, since no smaller factorial
contains k. Only the reverse implication for composite indices remains. -/
namespace OMA.R_oeis_a001013_R1
open OMA.S_oeis_a001013

def H1 : Prop := ∀ k : ℕ, 3 ≤ k →
  (IsJordanPolya k → FactorialOfSmaller k) ∧ (FactorialOfSmaller k → ¬ k.Prime)

def H2 : Prop := ∀ k : ℕ, 3 ≤ k → ¬ k.Prime → k ≠ 9 → k ≠ 10 →
  FactorialOfSmaller k → IsJordanPolya k
end OMA.R_oeis_a001013_R1
end
-- STEP oeis-a001013.R1.H1
example : OMA.R_oeis_a001013_R1.H1 := by
  unfold OMA.R_oeis_a001013_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a001013.R1.H1
-- END oeis-a001013.R1

-- ANC S oeis-a001438
section

/-!
# A001438: Maximal number of mutually orthogonal Latin squares (or MOLS) of order n.

Source: https://oeis.org/A001438
Credit: @mbilenko03

Conjecture (Parker and others): `a(10) = 2`, that is, the largest number of mutually orthogonal
Latin squares of order 10 is 2.

Conventions:
- A Latin square of order `n` is a function `L : Fin n → Fin n → Fin n` (row, column ↦ symbol)
  in which every row and every column is a bijection.
- Two Latin squares `L`, `M` of order `n` are orthogonal when the superimposed pairs
  `(L i j, M i j)` are all distinct, i.e. the map `(i, j) ↦ (L i j, M i j)` is injective.
- `HasMOLS n k`: there are `k` Latin squares of order `n` that are pairwise orthogonal.
  `maxMOLS n` is the supremum of such `k`, which is `a(n)` for `n ≥ 2` (for `n ≥ 2` the set is
  bounded by `n - 1`, so the supremum is a maximum; the convention `a(0) = a(1) = ∞` does not
  matter here). The conjecture is `maxMOLS 10 = 2`.
-/

namespace OMA.S_oeis_a001438

/-- `L` is a Latin square of order `n`: every row and every column is a bijection. -/
def IsLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ ∀ j, Function.Bijective (fun i => L i j)

/-- `L` and `M` are orthogonal: all superimposed pairs `(L i j, M i j)` are distinct. -/
def Orthogonal {n : ℕ} (L M : Fin n → Fin n → Fin n) : Prop :=
  Function.Injective (fun p : Fin n × Fin n => (L p.1 p.2, M p.1 p.2))

/-- There are `k` pairwise orthogonal Latin squares of order `n`. -/
def HasMOLS (n k : ℕ) : Prop :=
  ∃ L : Fin k → Fin n → Fin n → Fin n,
    (∀ a, IsLatin (L a)) ∧ ∀ a b, a ≠ b → Orthogonal (L a) (L b)

/-- The maximal number of mutually orthogonal Latin squares of order `n` (OEIS A001438). -/
noncomputable def maxMOLS (n : ℕ) : ℕ := sSup {k : ℕ | HasMOLS n k}

theorem main : maxMOLS 10 = 2 := by
  sorry

end OMA.S_oeis_a001438


end

-- BEGIN oeis-a001438.R1
section

/-!
Parker gave an explicit orthogonal pair of order ten in 1959. The
nonexistence of an orthogonal triple is the independent open direction.
-/

namespace OMA.R_oeis_a001438_R1

open OMA.S_oeis_a001438

private theorem restrictMOLS {n k l : ℕ} (hle : l ≤ k)
    (h : HasMOLS n k) : HasMOLS n l := by
  obtain ⟨L, hLatin, hOrthogonal⟩ := h
  refine ⟨fun i => L (Fin.castLE hle i), fun i => hLatin _, ?_⟩
  intro i j hij
  exact hOrthogonal _ _ (fun h => hij (Fin.castLE_injective hle h))

def H1 : Prop := HasMOLS 10 2

def H2 : Prop := ¬ HasMOLS 10 3
end OMA.R_oeis_a001438_R1
end
-- STEP oeis-a001438.R1.H1
example : OMA.R_oeis_a001438_R1.H1 := by
  unfold OMA.R_oeis_a001438_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a001438.R1.H1
-- END oeis-a001438.R1

-- ANC S oeis-a001570
section

/-!
# A001570: Perfect Powers Whose Squares Are Centered Hexagonal

Source: https://oeis.org/A001570
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

A001570 consists of positive integers `k` such that `k^2` is a centered hexagonal number, i.e.,
`k^2 = 3 * n * (n + 1) + 1` for some `n : ℕ`.

Conjecture (implied by Beal's conjecture): The only perfect power `k = a^b` (`b ≥ 2`) in A001570
is `k = 1`.
-/

namespace OMA.S_oeis_a001570

/-- A natural number `m` is centered hexagonal if `m = 3 * n * (n + 1) + 1` for some `n : ℕ`. -/
def IsCenteredHexagonal (m : ℕ) : Prop :=
  ∃ n : ℕ, m = 3 * n * (n + 1) + 1

/-- A natural number `k` is a perfect power if `k = a ^ b` for some `a : ℕ` and `b ≥ 2`. -/
def IsPerfectPower (k : ℕ) : Prop :=
  ∃ a b : ℕ, 2 ≤ b ∧ k = a ^ b

theorem main :
    ∀ k : ℕ, 0 < k → IsCenteredHexagonal (k ^ 2) → IsPerfectPower k → k = 1 := by
  sorry

end OMA.S_oeis_a001570


end

-- BEGIN oeis-a001570.R1
section

/-!
The centered hexagonal square equation gives (2k−1)(2k+1) = 3(2n+1)^2
with coprime factors. Removing 3 leaves each factor a square. The upper
factor cannot be the square by its residue modulo 8, since k is odd.
The two hypotheses work directly with the remaining simultaneous squares.
-/

namespace OMA.R_oeis_a001570_R1

open OMA.S_oeis_a001570

private theorem squareLeft {a b v : ℕ} (ha : a ≠ 0) (h : a.Coprime b) (he : a*b=v^2) :
    ∃ u, a=u^2 := by
  let f := a.factorization.mapRange (· / 2) (Nat.zero_div 2)
  let u := f.prod (· ^ ·)
  refine ⟨u, Nat.eq_of_factorization_eq ha (by simp [u,f]) ?_⟩
  intro p
  have hs (q : ℕ) (hq : q ∈ f.support) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hq)
  rw [Nat.factorization_pow, show u = f.prod (· ^ ·) from rfl,
    Nat.prod_pow_factorization_eq_self hs]
  have hd : 2 ∣ a.factorization p := by
    by_cases hz : a.factorization p=0
    · simp [hz]
    · have hf := congrArg (fun n : ℕ => n.factorization p) he
      rw [Nat.factorization_mul_of_coprime h, Finsupp.add_apply, Nat.factorization_pow] at hf
      have hdA : p ∣ a := by
        by_contra! hh
        exact hz (Nat.factorization_eq_zero_of_not_dvd hh)
      have hdB : ¬ p ∣ b := by
        intro hdB
        have := Nat.dvd_gcd hdA hdB
        rw [h.gcd_eq_one] at this
        have hh := Nat.dvd_one.mp this
        simp [hh] at hz
      rw [Nat.factorization_eq_zero_of_not_dvd hdB, add_zero] at hf
      exact ⟨v.factorization p,hf⟩
  simpa [f, Nat.mul_div_cancel' hd]

private theorem notUpperSquare (k u : ℕ) (hk : k%2=1) : 2*k+1≠u^2 := by
  intro h
  have hmod := Nat.pow_mod u 2 8
  have hsmall : ∀ r < 8, r^2%8=0 ∨ r^2%8=1 ∨ r^2%8=4 := by decide +kernel
  have hclasses := hsmall (u%8) (by omega)
  rw [← hmod, ← h] at hclasses
  omega

private theorem factors {k n : ℕ} (hk : 0 < k) (he : k^2=3*n*(n+1)+1) :
    ∃ u v : ℕ, 2*k-1=u^2 ∧ 2*k+1=3*v^2 := by
  have hkodd : k%2=1 := by
    have hn := Nat.mod_two_eq_zero_or_one n
    have h1 := Nat.mul_mod n (n+1) 2
    have h2 := Nat.pow_mod k 2 2
    have ht : n*(n+1)%2=0 := by
      rw [h1]
      rcases hn with h | h
      · simp [h]
      · have h' : (n+1)%2=0 := by omega
        simp [h']
    have h3 : (3*n*(n+1)+1)%2=1 := by
      rw [mul_assoc, Nat.add_mod, Nat.mul_mod, ht]
    rw [he, h3] at h2
    by_contra! hh
    have hl : k%2=0 := by omega
    simp [hl] at h2
  have hmul : (2*k-1)*(2*k+1)=3*(2*n+1)^2 := by
    have hsub : 2*k = (2*k-1)+1 := by omega
    nlinarith
  have hc : (2*k-1).Coprime (2*k+1) := by
    apply Nat.coprime_of_dvd
    intro p hp ha hb
    have hd := Nat.dvd_sub hb ha
    rw [show 2*k+1-(2*k-1)=2 by omega] at hd
    have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    subst p
    omega
  have h3d : 3 ∣ (2*k-1)*(2*k+1) := hmul ▸ dvd_mul_right 3 _
  rcases (show Nat.Prime 3 by decide).dvd_mul.mp h3d with h | h
  · obtain ⟨s,hs⟩ := h
    have hh : (2*k+1)*s=(2*n+1)^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      rw [← hmul,hs]
      ring
    obtain ⟨u,hu⟩ := squareLeft (by omega) (hc.coprime_dvd_left
      (show s ∣ 2*k-1 from ⟨3,hs.trans (mul_comm _ _)⟩)).symm hh
    exact (notUpperSquare k u hkodd hu).elim
  · obtain ⟨s,hs⟩ := h
    have hh : (2*k-1)*s=(2*n+1)^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      rw [← hmul,hs]
      ring
    have hcs := hc.coprime_dvd_right (show s ∣ 2*k+1 from ⟨3,hs.trans (mul_comm _ _)⟩)
    obtain ⟨u,hu⟩ := squareLeft (by omega) hcs hh
    have hs0 : s≠0 := by intro hh; simp [hh] at hs
    obtain ⟨v,hv⟩ := squareLeft hs0 hcs.symm (by rw [mul_comm]; exact hh)
    exact ⟨u,v,hu,hs.trans (congrArg (3*·) hv)⟩

def H1 : Prop :=
  ∀ a b u v : ℕ, 1 < a → 2 ≤ b → Even b →
    2*a^b-1=u^2 → 2*a^b+1=3*v^2 → False

def H2 : Prop :=
  ∀ a b u v : ℕ, 1 < a → 2 ≤ b → Odd b →
    2*a^b-1=u^2 → 2*a^b+1=3*v^2 → False
end OMA.R_oeis_a001570_R1
end
-- STEP oeis-a001570.R1.H1
example : OMA.R_oeis_a001570_R1.H1 := by
  unfold OMA.R_oeis_a001570_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a001570.R1.H1
-- END oeis-a001570.R1

-- ANC S oeis-a002070
section

/-!
# OEIS A002070: coefficients at primes of `x ∏ (1-x^k)²(1-x^(11k))²`

Source: https://oeis.org/A002070
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the coefficient of `x^p`, `p = prime(n)`, in `x ∏_{k ≥ 1} (1 - x^k)² (1 - x^(11k))²`.
Conjecture (OEIS entry):
`a(n) = ∑_{k=1}^{p} ∑_{y=1}^{p} ∑_{x=1}^{p} (A023900(k)/p) [gcd(f(x, y), p) = k]` with
`f(x, y) = x³ - x² - y² - y`, where `A023900` is the Dirichlet inverse of Euler's totient,
`A023900(k) = ∏_{q prime, q ∣ k} (1 - q)`.

Conventions:
* The coefficient of `x^p` only involves the factors with `k ≤ p`, so the product is truncated
  at `k ≤ p`. `p` ranges over all primes (equivalently `n ≥ 1`).
* `gcd` is `Int.gcd` (so `gcd(0, p) = p`); the sum is computed in `ℚ`.
-/

namespace OMA.S_oeis_a002070

open Polynomial

/-- Coefficient of `x^p` in `x ∏_{k ≥ 1} (1 - x^k)²(1 - x^(11k))²`. -/
noncomputable def coeffAt (p : ℕ) : ℤ :=
  (X * ∏ k ∈ Finset.range p, ((1 - X ^ (k + 1)) ^ 2 * (1 - X ^ (11 * (k + 1))) ^ 2 : ℤ[X])).coeff p

/-- `A023900(k) = ∏_{q ∣ k prime} (1 - q)`. -/
def A023900 (k : ℕ) : ℤ := ∏ q ∈ k.primeFactors, (1 - (q : ℤ))

/-- `f(x, y) = x³ - x² - y² - y`. -/
def f (x y : ℤ) : ℤ := x ^ 3 - x ^ 2 - y ^ 2 - y

/-- The conjectured triple sum. -/
def S (p : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 p, ∑ y ∈ Finset.Icc 1 p, ∑ x ∈ Finset.Icc 1 p,
    if Int.gcd (f x y) p = k then (A023900 k : ℚ) / p else 0

/-- For every prime `p`, the coefficient equals the triple sum. -/
theorem main : ∀ p : ℕ, p.Prime → (coeffAt p : ℚ) = S p := by
  sorry

end OMA.S_oeis_a002070


end

-- BEGIN oeis-a002070.R1
section

/-! A002070 split into the elementary evaluation of the triple sum and the point count.

For a prime `p`, `gcd(f(x, y), p)` is `p` or `1`, and `A023900(p) = 1 - p`, `A023900(1) = 1`,
so the triple sum collapses to `p - N(p)` with `N(p)` the number of `(x, y) ∈ [1, p]^2` with
`p ∣ x^3 - x^2 - y^2 - y`, the affine points of `y^2 + y = x^3 - x^2` over `F_p`. That is `H1`.

`H2` says the coefficient of `x^p` in `x ∏ (1 - x^k)^2 (1 - x^(11k))^2` is `p - N(p)`: the
Eichler-Shimura relation `a_p = p + 1 - #E(F_p)` for the modular curve `X_1(11)`, the deep part.
-/

namespace OMA.R_oeis_a002070_R1

open OMA.S_oeis_a002070

/-- The triple sum is `p` minus the number of affine points of `y^2 + y = x^3 - x^2` mod `p`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime →
    S p = (p : ℚ) - (((Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter
      (fun xy : ℕ × ℕ => (p : ℤ) ∣ f xy.1 xy.2)).card : ℚ)

/-- Eichler-Shimura for `X_1(11)`: the eta-product coefficient at `p` is `p - N(p)`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime →
    (coeffAt p : ℚ) = (p : ℚ) - (((Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter
      (fun xy : ℕ × ℕ => (p : ℤ) ∣ f xy.1 xy.2)).card : ℚ)
end OMA.R_oeis_a002070_R1
end
-- STEP oeis-a002070.R1.H1
example : OMA.R_oeis_a002070_R1.H1 := by
  unfold OMA.R_oeis_a002070_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a002070.R1.H1
-- END oeis-a002070.R1

-- ANC S oeis-a002143
section

/-!
# OEIS A002143: a cosecant formula for class numbers

Source: https://oeis.org/A002143
`A002143` lists the class numbers `h(-p)` of `ℚ(√-p)` for primes `p ≡ 3 (mod 4)`.
Conjecture (Zhi-Wei Sun): for every prime `p > 3` with `p ≡ 3 (mod 8)`,
`2 h(-p) √p = ∑_{k=1}^{(p-1)/2} csc(2π k²/p)`.

Conventions. `h(D)` for a negative discriminant `D` is the number of reduced primitive
positive definite binary quadratic forms `(a, b, c)` with `b² - 4ac = D`: `|b| ≤ a ≤ c`,
`gcd(a, b, c) = 1`, and `b ≥ 0` whenever `|b| = a` or `a = c`. For `D = -p` with `p > 3`
prime this is the class number of `ℚ(√-p)`.

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a002143

open Real

/-- The number of reduced primitive positive definite forms of discriminant `D < 0`. -/
noncomputable def h (D : ℤ) : ℕ :=
  ((Finset.Icc (1 : ℤ) D.natAbs ×ˢ Finset.Icc (-(D.natAbs : ℤ)) D.natAbs ×ˢ
      Finset.Icc (1 : ℤ) D.natAbs).filter fun t =>
    t.2.1 ^ 2 - 4 * t.1 * t.2.2 = D ∧ |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧
      Int.gcd (Int.gcd t.1 t.2.1) t.2.2 = 1 ∧
      ((|t.2.1| = t.1 ∨ t.1 = t.2.2) → 0 ≤ t.2.1)).card

theorem main :
    ∀ p : ℕ, p.Prime → 3 < p → p % 8 = 3 →
      2 * (h (-(p : ℤ)) : ℝ) * √p =
        ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), 1 / sin (2 * π * (k : ℝ) ^ 2 / p) := by
  sorry

end OMA.S_oeis_a002143


end

-- BEGIN oeis-a002143.R1
section

/-! Separate the trigonometric identity from the class-number formula.
Multiplication by a square root of -2 permutes the nonzero squares
when p is three modulo eight. The remaining identity is the cotangent
class-number formula of Berndt and Zaharescu, in Theorem 4.4 of Beck
and Halloran (arXiv:0804.0645), specialized to the Legendre character.
The formal class number here counts reduced forms. -/
namespace OMA.R_oeis_a002143_R1
open OMA.S_oeis_a002143 Real

def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], 3 < p → p % 8 = 3 →
  (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), 1 / sin (2 * π * (k : ℝ) ^ 2 / p)) =
    ∑ k ∈ Finset.Icc 1 (p - 1), (legendreSym p k : ℝ) * cot (π * (k : ℝ) / p)

def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], 3 < p → p % 8 = 3 →
  2 * (h (-(p : ℤ)) : ℝ) * √p = ∑ k ∈ Finset.Icc 1 (p - 1), (legendreSym p k : ℝ) * cot (π * (k : ℝ) / p)
end OMA.R_oeis_a002143_R1
end
-- STEP oeis-a002143.R1.H1
example : OMA.R_oeis_a002143_R1.H1 := by
  unfold OMA.R_oeis_a002143_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a002143.R1.H1
-- STEP oeis-a002143.R1.H2
example : OMA.R_oeis_a002143_R1.H2 := by
  unfold OMA.R_oeis_a002143_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a002143.R1.H2
-- END oeis-a002143.R1

-- ANC S oeis-a002450
section

/-!
# A002450: a(n) = (4^n - 1)/3

Source: https://oeis.org/A002450
Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

OEIS comment ("Collatz Conjecture Corollary"): except for powers of `2`, the Collatz iteration
of any positive integer must eventually reach some `a(n) = (4ⁿ - 1)/3` and hence terminate at `1`.

## Encoding

* The Collatz map is `n ↦ n / 2` for even `n` and `n ↦ 3n + 1` for odd `n`.
* "Reach `a(n)`" is read with `n ≥ 2` (so `a(n) ∈ {5, 21, 85, …}`): these are the odd numbers
  `x > 1` with `3x + 1` a power of two, i.e. the points from which a trajectory that does not
  start at a power of two enters the powers of two. (Allowing `a(1) = 1` would make the statement
  literally the Collatz conjecture.)
-/

namespace OMA.S_oeis_a002450

/-- One step of the Collatz map. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem main :
    ∀ n : ℕ, 0 < n → (¬ ∃ e : ℕ, n = 2 ^ e) →
      ∃ m k : ℕ, 2 ≤ k ∧ collatz^[m] n = (4 ^ k - 1) / 3 := by
  sorry

end OMA.S_oeis_a002450


end

-- BEGIN oeis-a002450.R1
section

/-! Characterize entry into the powers of two by the odd predecessor.
The remaining conjecture only asks for strict descent from each odd starting value above one. -/
namespace OMA.R_oeis_a002450_R1
open OMA.S_oeis_a002450

def H1 : Prop := ∀ n s : ℕ, 0 < n → (¬ ∃ e : ℕ, n = 2 ^ e) →
  (∃ e : ℕ, collatz^[s] n = 2 ^ e) →
  ∃ m k : ℕ, m < s ∧ 2 ≤ k ∧ collatz^[m] n = (4 ^ k - 1) / 3

def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → ∃ t, collatz^[t] n < n

theorem stepPos {n : ℕ} (pos : 0 < n) : 0 < collatz n := by
  unfold collatz
  split <;> omega

theorem iterPos {n : ℕ} (pos : 0 < n) (s : ℕ) : 0 < collatz^[s] n := by
  induction s with
  | zero => exact pos
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact stepPos ih

/-- Descent of odd orbits suffices, since every positive even start decreases immediately. -/
theorem reachesOne (descent : H2) (n : ℕ) (pos : 0 < n) :
    ∃ s : ℕ, collatz^[s] n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · exact ⟨0, one⟩
    have down : ∃ t : ℕ, collatz^[t] n < n := by
      by_cases even : n % 2 = 0
      · refine ⟨1, ?_⟩
        simp [collatz, even]
        omega
      · exact descent n (by omega) (by omega)
    obtain ⟨t, lt⟩ := down
    obtain ⟨s, last⟩ := ih (collatz^[t] n) lt (iterPos pos t)
    exact ⟨s + t, by simpa [Function.iterate_add_apply] using last⟩
end OMA.R_oeis_a002450_R1
end
-- STEP oeis-a002450.R1.H1
example : OMA.R_oeis_a002450_R1.H1 := by
  unfold OMA.R_oeis_a002450_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a002450.R1.H1
-- END oeis-a002450.R1

-- ANC S oeis-a003075
section

/-!
# OEIS A003075: minimal sorting networks for 13–16 inputs

Source: https://oeis.org/A003075
`a n` is the minimal number of comparators in an `n`-input sorting network:
0, 1, 3, 5, 9, 12, 16, 19, 25, 29, 35, 39 for `n = 1, …, 12`. It is conjectured that the
sequence continues 45, 51, 56, 60 (for `n = 13, 14, 15, 16`). `main` states these four values.

Conventions. A comparator network on `n` wires is a list of pairs `(i, j)` with `i < j`;
the comparator `(i, j)` replaces the values on wires `i` and `j` by their minimum and maximum
respectively. A sorting network turns every input `v : Fin n → ℕ` into a monotone output.

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a003075

/-- Apply the comparator `(i, j)` to `v`. -/
def comparator {n : ℕ} (c : Fin n × Fin n) (v : Fin n → ℕ) : Fin n → ℕ :=
  fun k => if k = c.1 then min (v c.1) (v c.2)
    else if k = c.2 then max (v c.1) (v c.2) else v k

/-- Run a comparator network (comparators applied from the head of the list). -/
def run {n : ℕ} (L : List (Fin n × Fin n)) (v : Fin n → ℕ) : Fin n → ℕ :=
  L.foldl (fun w c => comparator c w) v

/-- `L` is a sorting network on `n` wires. -/
def IsSortingNetwork {n : ℕ} (L : List (Fin n × Fin n)) : Prop :=
  (∀ c ∈ L, c.1 < c.2) ∧ ∀ v : Fin n → ℕ, Monotone (run L v)

/-- The minimal size of a sorting network on `n` wires. -/
noncomputable def minSize (n : ℕ) : ℕ :=
  sInf {s | ∃ L : List (Fin n × Fin n), IsSortingNetwork L ∧ L.length = s}

theorem main :
    minSize 13 = 45 ∧ minSize 14 = 51 ∧ minSize 15 = 56 ∧ minSize 16 = 60 := by
  sorry

end OMA.S_oeis_a003075


end

-- BEGIN oeis-a003075.R1
section

namespace OMA.R_oeis_a003075_R1

open OMA.S_oeis_a003075

/-- Upper bounds from the published comparator networks. -/
def H1 : Prop :=
  minSize 13 ≤ 45 ∧ minSize 14 ≤ 51 ∧ minSize 15 ≤ 56 ∧ minSize 16 ≤ 60

/-- The corresponding optimality bounds. -/
def H2 : Prop :=
  45 ≤ minSize 13 ∧ 51 ≤ minSize 14 ∧ 56 ≤ minSize 15 ∧ 60 ≤ minSize 16
end OMA.R_oeis_a003075_R1
end
-- STEP oeis-a003075.R1.H1
example : OMA.R_oeis_a003075_R1.H1 := by
  unfold OMA.R_oeis_a003075_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a003075.R1.H1
-- END oeis-a003075.R1

-- ANC S oeis-a003325
section

/-!
# Infinitely many common terms of A003325 and A052276

A003325 consists of sums of two positive cubes. A052276 consists of the
nonnegative values of a nonnegative cube plus or minus three. The comment
shared by both entries conjectures that their intersection is infinite.

Sources: https://oeis.org/A003325 and https://oeis.org/A052276
Credit: @justusklocke-cloud
-/

namespace OMA.S_oeis_a003325

/-- Common membership in A003325 and A052276. The second equality keeps
the minus-three case free of truncated natural-number subtraction. -/
def IsCommonTerm (n : ℕ) : Prop :=
  (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = a ^ 3 + b ^ 3) ∧
    ∃ c : ℕ, n = c ^ 3 + 3 ∨ n + 3 = c ^ 3

theorem main : {n : ℕ | IsCommonTerm n}.Infinite := by
  sorry

end OMA.S_oeis_a003325


end

-- BEGIN oeis-a003325.R1
section

/-!
A003325 is equivalent to the existence of infinitely many ordered integer
solutions to `x³ + y³ + z³ = 3`, the `k = 3` case of Heath-Brown's conjecture.

See Booker and Sutherland, *On a question of Mordell*,
https://arxiv.org/abs/2007.01209.
-/

namespace OMA.R_oeis_a003325_R1

open OMA.S_oeis_a003325

private theorem cube_mod_nine (x : ℤ) :
    x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have hlo := Int.emod_nonneg x (by norm_num : (9 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 9)
  have hpow : (x % 9) ^ 3 % 9 = x ^ 3 % 9 := (Int.mod_modEq x 9).pow 3
  rw [← hpow]
  interval_cases (x % 9) <;> decide

/-- Each cube in a solution is congruent to one modulo nine. -/
theorem cube_residues {x y z : ℤ} (h : x ^ 3 + y ^ 3 + z ^ 3 = 3) :
    x ^ 3 % 9 = 1 ∧ y ^ 3 % 9 = 1 ∧ z ^ 3 % 9 = 1 := by
  have hm : (x ^ 3 + y ^ 3 + z ^ 3) % 9 = 3 := by
    rw [h]
    decide
  rw [Int.add_emod, Int.add_emod (x ^ 3) (y ^ 3) 9] at hm
  rcases cube_mod_nine x with hx | hx | hx <;>
    rcases cube_mod_nine y with hy | hy | hy <;>
    rcases cube_mod_nine z with hz | hz | hz <;>
    norm_num [hx, hy, hz] at hm
  norm_num [hx, hy, hz]

private theorem cast_natAbs_of_neg {x : ℤ} (hx : x < 0) : (x.natAbs : ℤ) = -x := by
  simpa only [Int.natAbs_neg] using Int.natAbs_of_nonneg (neg_pos.mpr hx).le

private theorem coordinate_bounds {a b c : ℕ}
    (h : a ^ 3 + b ^ 3 = c ^ 3 + 3 ∨ a ^ 3 + b ^ 3 + 3 = c ^ 3) :
    a ≤ a ^ 3 + b ^ 3 + 3 ∧ b ≤ a ^ 3 + b ^ 3 + 3 ∧ c ≤ a ^ 3 + b ^ 3 + 3 := by
  have ha := Nat.le_self_pow (by decide : 3 ≠ 0) a
  have hb := Nat.le_self_pow (by decide : 3 ≠ 0) b
  have hc := Nat.le_self_pow (by decide : 3 ≠ 0) c
  rcases h with h | h <;> omega

private theorem mixed_sign_solution {x y z : ℤ}
    (h : x ^ 3 + y ^ 3 + z ^ 3 = 3)
    (hs : (0 < x ∧ 0 < y ∧ z < 0) ∨ (x < 0 ∧ y < 0 ∧ 0 < z)) :
    ∃ n, IsCommonTerm n ∧ x.natAbs ≤ n + 3 ∧ y.natAbs ≤ n + 3 ∧ z.natAbs ≤ n + 3 := by
  have he : x.natAbs ^ 3 + y.natAbs ^ 3 = z.natAbs ^ 3 + 3 ∨
      x.natAbs ^ 3 + y.natAbs ^ 3 + 3 = z.natAbs ^ 3 := by
    rcases hs with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
    · left
      have he : (x.natAbs : ℤ) ^ 3 + (y.natAbs : ℤ) ^ 3 = (z.natAbs : ℤ) ^ 3 + 3 := by
        rw [Int.natAbs_of_nonneg hx.le, Int.natAbs_of_nonneg hy.le, cast_natAbs_of_neg hz]
        nlinarith only [h]
      exact_mod_cast he
    · right
      have he : (x.natAbs : ℤ) ^ 3 + (y.natAbs : ℤ) ^ 3 + 3 = (z.natAbs : ℤ) ^ 3 := by
        rw [cast_natAbs_of_neg hx, cast_natAbs_of_neg hy, Int.natAbs_of_nonneg hz.le]
        nlinarith only [h]
      exact_mod_cast he
  have hx : x ≠ 0 := by rcases hs with ⟨hx, _, _⟩ | ⟨hx, _, _⟩ <;> omega
  have hy : y ≠ 0 := by rcases hs with ⟨_, hy, _⟩ | ⟨_, hy, _⟩ <;> omega
  exact ⟨_, ⟨⟨x.natAbs, y.natAbs, Int.natAbs_pos.mpr hx, Int.natAbs_pos.mpr hy, rfl⟩,
    z.natAbs, he⟩, coordinate_bounds he⟩

private theorem le_cube_of_pos {x : ℤ} (hx : 0 < x) : x ≤ x ^ 3 := by
  have h : (x.natAbs : ℤ) ≤ (x.natAbs : ℤ) ^ 3 := by
    exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) x.natAbs
  simpa only [Int.natAbs_of_nonneg hx.le] using h

private theorem cube_nonpos_of_neg {x : ℤ} (hx : x < 0) : x ^ 3 ≤ 0 := by
  simpa [pow_succ] using mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg x) hx.le

/-- Infinitely many ordered integer solutions of the equation studied by Mordell. -/
def H1 : Prop :=
  {p : ℤ × ℤ × ℤ | p.1 ^ 3 + p.2.1 ^ 3 + p.2.2 ^ 3 = 3}.Infinite

/-- A solution other than (1, 1, 1) gives a common term that bounds all its coordinates. -/
def H2 : Prop :=
  ∀ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = 3 →
    (x = 1 ∧ y = 1 ∧ z = 1) ∨
      ∃ n, IsCommonTerm n ∧ x.natAbs ≤ n + 3 ∧ y.natAbs ≤ n + 3 ∧ z.natAbs ≤ n + 3

/-- The transfer from integer solutions to common terms is unconditional. -/
theorem classify_solutions : H2 := by
  intro x y z h
  obtain ⟨hx, hy, hz⟩ := cube_residues h
  have hxn : x ≠ 0 := by rintro rfl; norm_num at hx
  have hyn : y ≠ 0 := by rintro rfl; norm_num at hy
  have hzn : z ≠ 0 := by rintro rfl; norm_num at hz
  have hyzx : y ^ 3 + z ^ 3 + x ^ 3 = 3 := by linarith only [h]
  have hzxy : z ^ 3 + x ^ 3 + y ^ 3 = 3 := by linarith only [h]
  rcases lt_or_gt_of_ne hxn with hx | hx <;>
    rcases lt_or_gt_of_ne hyn with hy | hy <;>
    rcases lt_or_gt_of_ne hzn with hz | hz
  · have hxc := cube_nonpos_of_neg hx
    have hyc := cube_nonpos_of_neg hy
    have hzc := cube_nonpos_of_neg hz
    omega
  · exact Or.inr (mixed_sign_solution h (Or.inr ⟨hx, hy, hz⟩))
  · obtain ⟨n, hn, hz', hx', hy'⟩ := mixed_sign_solution hzxy (Or.inr ⟨hz, hx, hy⟩)
    exact Or.inr ⟨n, hn, hx', hy', hz'⟩
  · obtain ⟨n, hn, hy', hz', hx'⟩ := mixed_sign_solution hyzx (Or.inl ⟨hy, hz, hx⟩)
    exact Or.inr ⟨n, hn, hx', hy', hz'⟩
  · obtain ⟨n, hn, hy', hz', hx'⟩ := mixed_sign_solution hyzx (Or.inr ⟨hy, hz, hx⟩)
    exact Or.inr ⟨n, hn, hx', hy', hz'⟩
  · obtain ⟨n, hn, hz', hx', hy'⟩ := mixed_sign_solution hzxy (Or.inl ⟨hz, hx, hy⟩)
    exact Or.inr ⟨n, hn, hx', hy', hz'⟩
  · exact Or.inr (mixed_sign_solution h (Or.inl ⟨hx, hy, hz⟩))
  · have hxc := le_cube_of_pos hx
    have hyc := le_cube_of_pos hy
    have hzc := le_cube_of_pos hz
    exact Or.inl (by omega)

private theorem natAbs_mem_Icc {x : ℤ} {N : ℕ} (hx : x.natAbs ≤ N) :
    x ∈ Set.Icc (-(N : ℤ)) (N : ℤ) := by
  change -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ)
  have hcast : (x.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hx
  by_cases hs : 0 ≤ x
  · rw [Int.natAbs_of_nonneg hs] at hcast
    omega
  · rw [cast_natAbs_of_neg (lt_of_not_ge hs)] at hcast
    omega

/-- Infinitely many common terms also give infinitely many solutions of the cubic equation. -/
theorem infinite_three_cube_solutions_of_infinite_common :
    (type_of% @OMA.S_oeis_a003325.main) → H1 := by
  intro hinf hfinite
  let value (p : ℤ × ℤ × ℤ) : ℕ := p.1.natAbs ^ 3 + p.2.1.natAbs ^ 3
  apply hinf ((hfinite.image value).subset ?_)
  intro n hn
  obtain ⟨⟨a, b, _, _, rfl⟩, c, hc⟩ := hn
  rcases hc with hc | hc
  · refine ⟨((a : ℤ), (b : ℤ), -(c : ℤ)), ?_, by simp [value]⟩
    change (a : ℤ) ^ 3 + (b : ℤ) ^ 3 + (-(c : ℤ)) ^ 3 = 3
    have hc' : (a : ℤ) ^ 3 + (b : ℤ) ^ 3 = (c : ℤ) ^ 3 + 3 := by exact_mod_cast hc
    nlinarith only [hc']
  · refine ⟨(-(a : ℤ), -(b : ℤ), (c : ℤ)), ?_, by simp [value]⟩
    change (-(a : ℤ)) ^ 3 + (-(b : ℤ)) ^ 3 + (c : ℤ) ^ 3 = 3
    have hc' : (a : ℤ) ^ 3 + (b : ℤ) ^ 3 + 3 = (c : ℤ) ^ 3 := by exact_mod_cast hc
    nlinarith only [hc']


end OMA.R_oeis_a003325_R1
end
-- STEP oeis-a003325.R1.H2
example : OMA.R_oeis_a003325_R1.H2 := by
  unfold OMA.R_oeis_a003325_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a003325.R1.H2
-- END oeis-a003325.R1

-- ANC S oeis-a003459
section

/-!
# A003459: Absolute primes (or permutable primes): every permutation of the digits is a prime.

Source: https://oeis.org/A003459
Credit: @mbilenko03

Conjecture (Max Alekseyev, Oct 08 2018): for `n ≥ 23`, `a(n) = A004022(n-21)`, where A004022 lists
the primes of the form `(10^k - 1)/9` (repunit primes: 11, R19, R23, …).

The known terms are `a(1..22) = 2, 3, 5, 7, 11, 13, 17, 31, 37, 71, 73, 79, 97, 113, 131, 199, 311,
337, 373, 733, 919, 991`, and `A004022(1) = 11`. Every repunit prime is permutable (all its digits
are equal), and 11 is the only repunit prime `≤ 991`. So the conjecture says exactly that the
permutable primes greater than `991 = a(22)` are the repunit primes greater than 11, listed in the
same order; equivalently, every permutable prime greater than 991 is a repunit. `main` states it
in this form, which does not need the sequences to be infinite.

Conventions:
- Digits are base 10, via `Nat.digits 10` (least significant first; the order does not matter
  since all permutations are taken). A permutation of the digit list is read back with
  `Nat.ofDigits 10`. A number containing the digit 0 is never permutable (a permutation ending in
  0 gives a multiple of 10), so leading zeros play no role.
- `IsPermutablePrime p` already implies `p` is prime (take the identity permutation).
- A repunit is `(10^k - 1)/9` for some `k`.
-/

namespace OMA.S_oeis_a003459

/-- Every permutation of the decimal digits of `p` is (the digit list of) a prime. -/
def IsPermutablePrime (p : ℕ) : Prop :=
  ∀ l : List ℕ, l.Perm (Nat.digits 10 p) → (Nat.ofDigits 10 l).Prime

theorem main : ∀ p : ℕ, IsPermutablePrime p → 991 < p → ∃ k : ℕ, p = (10 ^ k - 1) / 9 := by
  sorry

end OMA.S_oeis_a003459


end

-- BEGIN oeis-a003459.R1
section

/-! Every multidigit permutable prime consists of repetitions of one
admissible digit, with at most one exceptional position. For a digit
repeated at least five times, a seven-digit suffix would otherwise force
divisibility by seven. The remaining multiplicities form a finite set.
The open step asks whether any such near-repdigit beyond 991 can fail
to be a repunit. See A. Slinko, Absolute Primes (arXiv:1811.08613),
for the classical digit restriction. -/
namespace OMA.R_oeis_a003459_R1
open OMA.S_oeis_a003459

def H1 : Prop := ∀ p : ℕ, 10 ≤ p → IsPermutablePrime p →
  (∀ j ∈ Nat.digits 10 p, j ∈ [1, 3, 7, 9]) ∧
    (∃ a : ℕ, (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count a + 1)

def H2 : Prop := ∀ p : ℕ, 991 < p → IsPermutablePrime p →
  ((∀ j ∈ Nat.digits 10 p, j ∈ [1, 3, 7, 9]) ∧
    (∃ a : ℕ, (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count a + 1)) →
  ∃ k : ℕ, p = (10 ^ k - 1) / 9
end OMA.R_oeis_a003459_R1
end
-- STEP oeis-a003459.R1.H1
example : OMA.R_oeis_a003459_R1.H1 := by
  unfold OMA.R_oeis_a003459_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a003459.R1.H1
-- END oeis-a003459.R1

-- ANC S oeis-a004277
section

/-!
# OEIS A004277: 1 together with positive even numbers.

Source: https://oeis.org/A004277
Credit: @unserus

The OEIS entry states: "Conjecturally, the differences of two consecutive primes
(without repetition)." That is, the distinct values of `prime(n+1) - prime(n)`,
listed in increasing order, are exactly the terms of A004277: `1, 2, 4, 6, 8, ...`.
Since A004277 is strictly increasing, this is the set equality stated below.
The value `1` comes from the gap `3 - 2`; the content of the conjecture is that every
positive even number occurs as a gap between consecutive primes.
-/

namespace OMA.S_oeis_a004277

/-- The terms of A004277, as a set: `1` together with the positive even numbers. -/
def a004277Set : Set ℕ := {1} ∪ {n : ℕ | 0 < n ∧ Even n}

/-- The difference of two consecutive primes, `prime(n+1) - prime(n)`, with the first prime
(`2`) at index zero. -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n

/-- The differences of two consecutive primes, without repetition, are exactly the terms of
A004277. -/
theorem main : Set.range primeGap = a004277Set := by
  sorry

end OMA.S_oeis_a004277


end

-- BEGIN oeis-a004277.R1
section

-- Reduction oeis-a004277.R1 of A004277: the prime gaps are exactly 1 and the positive even numbers.
-- Credit: @PieLord757
-- Proved here: every gap is 1 (between 2 and 3) or a positive even number (two odd primes), and
-- the gap 1 occurs. What remains is that every positive even number occurs as a gap between
-- consecutive primes: H1 for gaps up to 100, H2 for gaps above 100.

namespace OMA.R_oeis_a004277_R1

open OMA.S_oeis_a004277

/-- Every positive even number up to 100 is a gap between consecutive primes. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → Even k → k ≤ 100 → ∃ n : ℕ, primeGap n = k

/-- Every even number above 100 is a gap between consecutive primes. -/
def H2 : Prop := ∀ k : ℕ, 100 < k → Even k → ∃ n : ℕ, primeGap n = k

lemma nth_odd (m : ℕ) : Odd (Nat.nth Nat.Prime (m + 1)) := by
  have hp := Nat.prime_nth_prime (m + 1)
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (m + 1) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at hlt
  rcases hp.eq_two_or_odd' with h | h
  · omega
  · exact h
end OMA.R_oeis_a004277_R1
end
-- STEP oeis-a004277.R1.H1
example : OMA.R_oeis_a004277_R1.H1 := by
  unfold OMA.R_oeis_a004277_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a004277.R1.H1
-- END oeis-a004277.R1

-- ANC S oeis-a004432
section

/-!
# A004432: Numbers that are the sum of 3 distinct nonzero squares.

Source: https://oeis.org/A004432
Credit: @ShoQo

Conjecture (Jeffrey Shallit, Jan 15 2017): a number n is a sum of 3 squares, but not a sum of
3 distinct nonzero squares, if and only if it is of the form 4^j*s, where j >= 0 and s in
{1, 2, 3, 5, 6, 9, 10, 11, 13, 17, 18, 19, 22, 25, 27, 33, 34, 37, 43, 51, 57, 58, 67, 73, 82,
85, 97, 99, 102, 123, 130, 163, 177, 187, 193, 267, 627, 697}.

Formalization notes:
* "Sum of 3 squares" allows zero squares (A000378); "sum of 3 distinct nonzero squares" is
  membership in this sequence, A004432.
* The source's parenthetical "(i.e., is in A004432 but not A000408)" does not match its own
  sentence (A000408 is the sums of 3 nonzero squares), so we follow the sentence itself, which
  is the version that agrees with the data: checked for all 1 <= n <= 200000.
* `n` ranges over positive integers: `n = 0` is a sum of three squares but not of the form
  `4^j * s` with `s` in the list, so the sentence is about positive numbers.
-/

namespace OMA.S_oeis_a004432

/-- `n` is a sum of three squares of natural numbers (zeros allowed). -/
def IsSumOfThreeSquares (n : ℕ) : Prop :=
  ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- `n` is a sum of three distinct nonzero squares (membership in A004432). -/
def IsSumOfThreeDistinctNonzeroSquares (n : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ n = a ^ 2 + b ^ 2 + c ^ 2

/-- Shallit's finite list of exceptional cores. -/
def exceptions : Finset ℕ :=
  {1, 2, 3, 5, 6, 9, 10, 11, 13, 17, 18, 19, 22, 25, 27, 33, 34, 37, 43, 51, 57, 58, 67, 73, 82,
    85, 97, 99, 102, 123, 130, 163, 177, 187, 193, 267, 627, 697}

theorem main :
    ∀ n : ℕ, 0 < n →
      ((IsSumOfThreeSquares n ∧ ¬ IsSumOfThreeDistinctNonzeroSquares n) ↔
        ∃ j s : ℕ, s ∈ exceptions ∧ n = 4 ^ j * s) := by
  sorry

end OMA.S_oeis_a004432


end

-- BEGIN oeis-a004432.R1
section

/-!
Any three-square representation of a multiple of four uses three even
coordinates. Descend to a core that is odd or is two modulo four.
For every listed core, verify a representation and rule out distinct positive coordinates.
-/

namespace OMA.R_oeis_a004432_R1

open OMA.S_oeis_a004432

/-- Odd exceptional cores must belong to the stated list. -/
def H1 : Prop :=
  ∀ s : ℕ, s % 2 = 1 → IsSumOfThreeSquares s →
    ¬ IsSumOfThreeDistinctNonzeroSquares s → s ∈ exceptions

/-- Exceptional cores which are two modulo four must belong to the stated list. -/
def H2 : Prop :=
  ∀ s : ℕ, s % 4 = 2 → IsSumOfThreeSquares s →
    ¬ IsSumOfThreeDistinctNonzeroSquares s → s ∈ exceptions

section Proof

private theorem halve {n a b c : ℕ} (he : 4 * n = a ^ 2 + b ^ 2 + c ^ 2) :
    a = 2 * (a / 2) ∧ b = 2 * (b / 2) ∧ c = 2 * (c / 2) ∧
      n = (a / 2) ^ 2 + (b / 2) ^ 2 + (c / 2) ^ 2 := by
  have table : ∀ a b c : Fin 4,
      (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 4 = 0 →
        a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0 := by decide
  have hm := (((Nat.mod_modEq a 4).pow 2).add ((Nat.mod_modEq b 4).pow 2)).add
    ((Nat.mod_modEq c 4).pow 2)
  change _ % 4 = (a ^ 2 + b ^ 2 + c ^ 2) % 4 at hm
  rw [← he, Nat.mul_mod_right] at hm
  obtain ⟨ha, hb, hc⟩ := table ⟨a % 4, Nat.mod_lt _ (by decide)⟩
    ⟨b % 4, Nat.mod_lt _ (by decide)⟩ ⟨c % 4, Nat.mod_lt _ (by decide)⟩ hm
  change a % 4 % 2 = 0 at ha
  change b % 4 % 2 = 0 at hb
  change c % 4 % 2 = 0 at hc
  have ea : a = 2 * (a / 2) := by omega
  have eb : b = 2 * (b / 2) := by omega
  have ec : c = 2 * (c / 2) := by omega
  refine ⟨ea, eb, ec, (Nat.mul_left_cancel_iff (by decide : 0 < 4)).mp ?_⟩
  calc
    4 * n = a ^ 2 + b ^ 2 + c ^ 2 := he
    _ = 4 * ((a / 2) ^ 2 + (b / 2) ^ 2 + (c / 2) ^ 2) := by
      conv_lhs => rw [ea, eb, ec]
      ring

private theorem scale (n : ℕ) :
    (IsSumOfThreeSquares (4 * n) ∧ ¬ IsSumOfThreeDistinctNonzeroSquares (4 * n)) ↔
      (IsSumOfThreeSquares n ∧ ¬ IsSumOfThreeDistinctNonzeroSquares n) := by
  constructor
  · rintro ⟨⟨a, b, c, he⟩, h⟩
    exact ⟨⟨a / 2, b / 2, c / 2, (halve he).2.2.2⟩, by
      rintro ⟨x, y, z, hx, hy, hz, e⟩
      exact h ⟨2*x, 2*y, 2*z, by omega, by omega, by omega, by rw [e]; ring⟩⟩
  · rintro ⟨⟨a, b, c, he⟩, h⟩
    refine ⟨⟨2*a, 2*b, 2*c, by rw [he]; ring⟩, ?_⟩
    rintro ⟨x, y, z, hx, hy, hz, e⟩
    obtain ⟨ex, ey, ez, eh⟩ := halve e
    exact h ⟨x / 2, y / 2, z / 2, by omega, by omega, by omega, eh⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
private theorem finite_nonrepresentation :
    ∀ a b c : Fin 27, 0 < a.val → a.val < b.val → b.val < c.val →
      a.val ^ 2 + b.val ^ 2 + c.val ^ 2 ∉ exceptions := by
  decide +kernel

private theorem listed_core {s : ℕ} (hs : s ∈ exceptions) :
    IsSumOfThreeSquares s ∧ ¬ IsSumOfThreeDistinctNonzeroSquares s := by
  have hbound : s ≤ 697 := by
    have h : ∀ s ∈ exceptions, s ≤ 697 := by
      intro s hs
      fin_cases hs <;> decide
    exact h s hs
  constructor
  · fin_cases hs
    all_goals first
    | exact ⟨0, 0, 1, by decide⟩
    | exact ⟨0, 1, 1, by decide⟩
    | exact ⟨1, 1, 1, by decide⟩
    | exact ⟨0, 1, 2, by decide⟩
    | exact ⟨1, 1, 2, by decide⟩
    | exact ⟨0, 0, 3, by decide⟩
    | exact ⟨0, 1, 3, by decide⟩
    | exact ⟨1, 1, 3, by decide⟩
    | exact ⟨0, 2, 3, by decide⟩
    | exact ⟨0, 1, 4, by decide⟩
    | exact ⟨0, 3, 3, by decide⟩
    | exact ⟨1, 3, 3, by decide⟩
    | exact ⟨2, 3, 3, by decide⟩
    | exact ⟨0, 0, 5, by decide⟩
    | exact ⟨1, 1, 5, by decide⟩
    | exact ⟨1, 4, 4, by decide⟩
    | exact ⟨0, 3, 5, by decide⟩
    | exact ⟨0, 1, 6, by decide⟩
    | exact ⟨3, 3, 5, by decide⟩
    | exact ⟨1, 1, 7, by decide⟩
    | exact ⟨2, 2, 7, by decide⟩
    | exact ⟨0, 3, 7, by decide⟩
    | exact ⟨3, 3, 7, by decide⟩
    | exact ⟨0, 3, 8, by decide⟩
    | exact ⟨0, 1, 9, by decide⟩
    | exact ⟨0, 2, 9, by decide⟩
    | exact ⟨0, 4, 9, by decide⟩
    | exact ⟨1, 7, 7, by decide⟩
    | exact ⟨1, 1, 10, by decide⟩
    | exact ⟨1, 1, 11, by decide⟩
    | exact ⟨0, 3, 11, by decide⟩
    | exact ⟨1, 9, 9, by decide⟩
    | exact ⟨2, 2, 13, by decide⟩
    | exact ⟨3, 3, 13, by decide⟩
    | exact ⟨0, 7, 12, by decide⟩
    | exact ⟨5, 11, 11, by decide⟩
    | exact ⟨1, 1, 25, by decide⟩
    | exact ⟨0, 11, 24, by decide⟩
  · rintro ⟨a, b, c, ha, hab, hbc, he⟩
    have hc : c < 27 := by
      by_contra! h
      have hh : 27 ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left h 2
      omega
    exact finite_nonrepresentation ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, hc⟩
      ha hab hbc (he ▸ hs)

private theorem listed_scale (i : ℕ) {s : ℕ} (hs : s ∈ exceptions) :
    IsSumOfThreeSquares (4 ^ i * s) ∧
      ¬ IsSumOfThreeDistinctNonzeroSquares (4 ^ i * s) := by
  induction i with
  | zero => simpa using listed_core hs
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact (scale _).2 ih
end Proof
end OMA.R_oeis_a004432_R1
end
-- STEP oeis-a004432.R1.H2
example : OMA.R_oeis_a004432_R1.H2 := by
  unfold OMA.R_oeis_a004432_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a004432.R1.H2
-- END oeis-a004432.R1

-- BEGIN oeis-a004432.R2
section

-- Credit: @MattGaiser

namespace OMA.R_oeis_a004432_R2

open OMA.S_oeis_a004432

/-- Descent for positive cores that are not divisible by four. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → IsSumOfThreeSquares n → ¬ IsSumOfThreeDistinctNonzeroSquares n →
    n ∈ exceptions ∨ ∃ s k : ℕ, n = k ^ 2 * s ∧ 2 ^ 30 ≤ s ∧ Squarefree s ∧
      IsSumOfThreeSquares s ∧ ¬ IsSumOfThreeDistinctNonzeroSquares s

/-- The determinant and prime estimates confine a large squarefree exception
to a finite interval and constrain its odd prime factors and splitting primes. -/
def H2 : Prop :=
  ∀ s : ℕ, 2 ^ 30 ≤ s → Squarefree s → IsSumOfThreeSquares s → ¬ IsSumOfThreeDistinctNonzeroSquares s →
    s < 2 ^ 39 ∧ s < 2 ^ (22 + 2 * (s.primeFactors.erase 2).card) ∧
    (∃ f : Bool, ∀ p ∈ s.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = (if f then 3 else 5)) ∧
    ¬ (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (s : ZMod p) = 0)

/-- Finite factor sieve for the odd prime residues 1 and 5 modulo 8. -/
def H3 : Prop :=
  ∀ s : ℕ, 2 ^ 30 ≤ s → s < 2 ^ 39 →
    (∀ p ∈ s.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = 5) →
    2 ^ (22 + 2 * (s.primeFactors.erase 2).card) ≤ s ∨
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (s : ZMod p) = 0

/-- Finite factor sieve for the odd prime residues 1 and 3 modulo 8. -/
def H4 : Prop :=
  ∀ s : ℕ, 2 ^ 30 ≤ s → s < 2 ^ 39 →
    (∀ p ∈ s.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = 3) →
    2 ^ (22 + 2 * (s.primeFactors.erase 2).card) ≤ s ∨
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (s : ZMod p) = 0

section Proof

private theorem square_mod_four (a : ℕ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  have h := Nat.mod_lt a (by decide : 0 < 4)
  have hs : a ^ 2 % 4 = (a % 4) ^ 2 % 4 := by simp [Nat.pow_mod]
  interval_cases (a % 4) <;> norm_num at * <;> omega

private theorem even_of_three_squares (a b c : ℕ)
    (h : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0) : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have ha := square_mod_four a
  have hb := square_mod_four b
  have hc := square_mod_four c
  have hm : (a ^ 2 % 4 + b ^ 2 % 4 + c ^ 2 % 4) % 4 = 0 := by simpa [Nat.add_mod] using h
  have ea : a ^ 2 % 4 = 0 := by omega
  have eb : b ^ 2 % 4 = 0 := by omega
  have ec : c ^ 2 % 4 = 0 := by omega
  have even_sq (x : ℕ) (hx : x ^ 2 % 4 = 0) : 2 ∣ x := by
    have hm2 : x ^ 2 % 2 = 0 := by omega
    have : x % 2 = 0 := by
      have ht := Nat.mod_lt x (by decide : 0 < 2)
      have hs : x ^ 2 % 2 = (x % 2) ^ 2 % 2 := by simp [Nat.pow_mod]
      interval_cases (x % 2) <;> norm_num at * <;> omega
    exact Nat.dvd_of_mod_eq_zero this
  exact ⟨even_sq a ea, even_sq b eb, even_sq c ec⟩

private theorem threeSquares_four (n : ℕ) : IsSumOfThreeSquares (4*n) ↔ IsSumOfThreeSquares n := by
  constructor
  · rintro ⟨a,b,c,h⟩
    have hv : (a^2+b^2+c^2) % 4 = 0 := by rw [← h]; omega
    obtain ⟨⟨a, rfl⟩,⟨b, rfl⟩,⟨c, rfl⟩⟩ := even_of_three_squares a b c hv
    refine ⟨a,b,c, ?_⟩
    nlinarith
  · rintro ⟨a,b,c,h⟩
    refine ⟨2*a,2*b,2*c, ?_⟩
    nlinarith

private theorem distinct_four (n : ℕ) : IsSumOfThreeDistinctNonzeroSquares (4*n) ↔ IsSumOfThreeDistinctNonzeroSquares n := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,h⟩
    have hv : (a^2+b^2+c^2) % 4 = 0 := by rw [← h]; omega
    obtain ⟨⟨a, rfl⟩,⟨b, rfl⟩,⟨c, rfl⟩⟩ := even_of_three_squares a b c hv
    refine ⟨a,b,c, by omega, by omega, by omega, ?_⟩
    nlinarith
  · rintro ⟨a,b,c,ha,hb,hc,h⟩
    refine ⟨2*a,2*b,2*c, by omega, by omega, by omega, ?_⟩
    nlinarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
private theorem finite_nonrepresentation :
    ∀ a b c : Fin 27, 0 < a.val → a.val < b.val → b.val < c.val →
      a.val ^ 2 + b.val ^ 2 + c.val ^ 2 ∉ exceptions := by
  decide +kernel

private theorem listed_core {s : ℕ} (hs : s ∈ exceptions) :
    IsSumOfThreeSquares s ∧ ¬ IsSumOfThreeDistinctNonzeroSquares s := by
  have hbound : s ≤ 697 := by
    have h : ∀ s ∈ exceptions, s ≤ 697 := by
      intro s hs
      fin_cases hs <;> decide
    exact h s hs
  constructor
  · fin_cases hs
    all_goals first
    | exact ⟨0, 0, 1, by decide⟩
    | exact ⟨0, 1, 1, by decide⟩
    | exact ⟨1, 1, 1, by decide⟩
    | exact ⟨0, 1, 2, by decide⟩
    | exact ⟨1, 1, 2, by decide⟩
    | exact ⟨0, 0, 3, by decide⟩
    | exact ⟨0, 1, 3, by decide⟩
    | exact ⟨1, 1, 3, by decide⟩
    | exact ⟨0, 2, 3, by decide⟩
    | exact ⟨0, 1, 4, by decide⟩
    | exact ⟨0, 3, 3, by decide⟩
    | exact ⟨1, 3, 3, by decide⟩
    | exact ⟨2, 3, 3, by decide⟩
    | exact ⟨0, 0, 5, by decide⟩
    | exact ⟨1, 1, 5, by decide⟩
    | exact ⟨1, 4, 4, by decide⟩
    | exact ⟨0, 3, 5, by decide⟩
    | exact ⟨0, 1, 6, by decide⟩
    | exact ⟨3, 3, 5, by decide⟩
    | exact ⟨1, 1, 7, by decide⟩
    | exact ⟨2, 2, 7, by decide⟩
    | exact ⟨0, 3, 7, by decide⟩
    | exact ⟨3, 3, 7, by decide⟩
    | exact ⟨0, 3, 8, by decide⟩
    | exact ⟨0, 1, 9, by decide⟩
    | exact ⟨0, 2, 9, by decide⟩
    | exact ⟨0, 4, 9, by decide⟩
    | exact ⟨1, 7, 7, by decide⟩
    | exact ⟨1, 1, 10, by decide⟩
    | exact ⟨1, 1, 11, by decide⟩
    | exact ⟨0, 3, 11, by decide⟩
    | exact ⟨1, 9, 9, by decide⟩
    | exact ⟨2, 2, 13, by decide⟩
    | exact ⟨3, 3, 13, by decide⟩
    | exact ⟨0, 7, 12, by decide⟩
    | exact ⟨5, 11, 11, by decide⟩
    | exact ⟨1, 1, 25, by decide⟩
    | exact ⟨0, 11, 24, by decide⟩
  · rintro ⟨a, b, c, ha, hab, hbc, he⟩
    have hc : c < 27 := by
      by_contra! h
      have hh : 27 ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left h 2
      omega
    exact finite_nonrepresentation ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, hc⟩
      ha hab hbc (he ▸ hs)

private theorem listed_scale (i : ℕ) {s : ℕ} (hs : s ∈ exceptions) :
    IsSumOfThreeSquares (4 ^ i * s) ∧
      ¬ IsSumOfThreeDistinctNonzeroSquares (4 ^ i * s) := by
  induction i with
  | zero => simpa using listed_core hs
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact ⟨(threeSquares_four _).mpr ih.1, mt (distinct_four _).mp ih.2⟩
end Proof
end OMA.R_oeis_a004432_R2
end
-- STEP oeis-a004432.R2.H1
example : OMA.R_oeis_a004432_R2.H1 := by
  unfold OMA.R_oeis_a004432_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a004432.R2.H1
-- STEP oeis-a004432.R2.H2
example : OMA.R_oeis_a004432_R2.H2 := by
  unfold OMA.R_oeis_a004432_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a004432.R2.H2
-- STEP oeis-a004432.R2.H3
example : OMA.R_oeis_a004432_R2.H3 := by
  unfold OMA.R_oeis_a004432_R2.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a004432.R2.H3
-- STEP oeis-a004432.R2.H4
example : OMA.R_oeis_a004432_R2.H4 := by
  unfold OMA.R_oeis_a004432_R2.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a004432.R2.H4
-- END oeis-a004432.R2

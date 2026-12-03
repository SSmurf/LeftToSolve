import Mathlib
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Bounds.Defs
set_option maxHeartbeats 40000

-- ANC S oeis-a046932
section

/-!
# OEIS A046932: period of `xⁿ + x + 1` over GF(2), Bartholdi's conjecture

Source: https://oeis.org/A046932
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the period of `xⁿ + x + 1` over `GF(2)`: the least `m > 0` such that `xⁿ + x + 1`
divides `x^m + 1`. Conjectures (OEIS entry): `a(2^k - 1) = 2^(a(k)) - 1` (Bartholdi, 2000), and
more generally `a((2^(km) - 1)/(2^m - 1)) = (2^(a(k) m) - 1)/(2^m - 1)` (for `m = 1` this is
Bartholdi's conjecture).

Conventions:
* `n ≥ 2`, so `xⁿ + x + 1` has nonzero constant term and the period exists; in the conjectures
  `k ≥ 2` and `m ≥ 1`. `main` states the general conjecture together with Bartholdi's.
-/

namespace OMA.S_oeis_a046932

open Polynomial

/-- The period of `xⁿ + x + 1` over `GF(2)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ (X ^ n + X + 1 : (ZMod 2)[X]) ∣ X ^ m + 1}

/-- Bartholdi's conjecture and its generalisation. -/
theorem main :
    (∀ k : ℕ, 2 ≤ k → a (2 ^ k - 1) = 2 ^ a k - 1) ∧
    (∀ k m : ℕ, 2 ≤ k → 1 ≤ m →
      a ((2 ^ (k * m) - 1) / (2 ^ m - 1)) = (2 ^ (a k * m) - 1) / (2 ^ m - 1)) := by
  sorry

end OMA.S_oeis_a046932


end

-- BEGIN oeis-a046932.R1
section

/-! Separate a period produced by Frobenius linearization from the assertion
that no proper divisor of that period is a period. -/
namespace OMA.R_oeis_a046932_R1
open OMA.S_oeis_a046932
def H1 : Prop := ∀ k m : ℕ, 2 ≤ k → 1 ≤ m →
    a ((2^(k*m)-1)/(2^m-1)) ∣ (2^(a k*m)-1)/(2^m-1)
def H2 : Prop := ∀ k m : ℕ, 2 ≤ k → 1 ≤ m →
    (2^(a k*m)-1)/(2^m-1) ∣ a ((2^(k*m)-1)/(2^m-1))
end OMA.R_oeis_a046932_R1
end
-- STEP oeis-a046932.R1.H1
example : OMA.R_oeis_a046932_R1.H1 := by
  unfold OMA.R_oeis_a046932_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a046932.R1.H1
-- END oeis-a046932.R1

-- ANC S oeis-a048200
section

/-!
# A048200: minimal pair-exchange / set-rotate sequences reversing n elements

Source: https://oeis.org/A048200
Credit: @sntntHb

`a(n)` is the minimal length of a sequence of operations reversing `n` distinct ordered elements,
where the two allowed operations are a left-rotate (the leftmost element moves to the right end)
and a pair-exchange of the two leftmost elements. The entry records the conjecture
(Sai Satwik Kuppili and Bhadrachalam Chitturi, Jun 09 2020):
`a(n) = 3n^2/4 - 2n` if `n` is even and `a(n) = (3n^2 - 10n + 15)/4` if `n` is odd.

The data `0, 1, 2, 4, 10, 15, 23, 32, 42, 55, 67, 84, 98, 119` starts at `n = 1`. The formula
agrees with every listed term from `n = 4` on (for `n = 3` it gives 3 while `a(3) = 2`), so the
conjecture is stated for `n ≥ 4`. Divisions are cleared: for even `n`, `4 a(n) + 8 n = 3 n^2`; for
odd `n`, `4 a(n) + 10 n = 3 n^2 + 15`.

The `n` elements are `0, 1, ..., n - 1` in a list, operation `true` is the left-rotate
`List.rotate 1` and operation `false` exchanges the first two entries. A word of operations is
applied from left to right, and `a n` is the least length of a word sending `List.range n` to its
reverse (rotations and adjacent exchanges generate all permutations, so such words exist).
-/

namespace OMA.S_oeis_a048200

/-- Exchange the two leftmost elements. -/
def exch : List ℕ → List ℕ
  | x :: y :: t => y :: x :: t
  | l => l

/-- One operation: `true` is a left-rotate, `false` is a pair-exchange. -/
def step (l : List ℕ) (b : Bool) : List ℕ := if b then l.rotate 1 else exch l

/-- Apply a word of operations from left to right. -/
def run (w : List Bool) (l : List ℕ) : List ℕ := w.foldl step l

/-- OEIS A048200: the minimal length of a word reversing `n` ordered elements. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ w : List Bool, w.length = k ∧ run w (List.range n) = (List.range n).reverse}

/-- The Kuppili-Chitturi conjecture for A048200, for `n ≥ 4`. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    (Even n → 4 * a n + 8 * n = 3 * n ^ 2) ∧ (Odd n → 4 * a n + 10 * n = 3 * n ^ 2 + 15) := by
  sorry

end OMA.S_oeis_a048200


end

-- BEGIN oeis-a048200.R1
section

-- Reduction oeis-a048200.R1 of the Kuppili-Chitturi reversal-length formula.
-- Credit: @Ciphore
-- The lower bound is the optimality half; the upper bound is the constructive half.

namespace OMA.R_oeis_a048200_R1

open OMA.S_oeis_a048200

/-- Lower bounds for the minimal reversal length, in the parity-cleared forms. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n →
    (Even n → 3 * n ^ 2 ≤ 4 * a n + 8 * n) ∧
    (Odd n → 3 * n ^ 2 + 15 ≤ 4 * a n + 10 * n)

/-- Upper bounds for the minimal reversal length, in the parity-cleared forms. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n →
    (Even n → 4 * a n + 8 * n ≤ 3 * n ^ 2) ∧
    (Odd n → 4 * a n + 10 * n ≤ 3 * n ^ 2 + 15)
end OMA.R_oeis_a048200_R1
end
-- STEP oeis-a048200.R1.H1
example : OMA.R_oeis_a048200_R1.H1 := by
  unfold OMA.R_oeis_a048200_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a048200.R1.H1
-- STEP oeis-a048200.R1.H2
example : OMA.R_oeis_a048200_R1.H2 := by
  unfold OMA.R_oeis_a048200_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a048200.R1.H2
-- END oeis-a048200.R1

-- ANC S oeis-a050412
section

/-!
# OEIS A050412: the Riesel problem

Source: https://oeis.org/A050412
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Start with `n` and repeatedly apply `x ↦ 2x + 1` until reaching a prime; `a(n)` is the number of
steps, or `0` if no prime is ever reached. Conjectures (OEIS entry): `509203` is the smallest
Riesel number, i.e. the least `n` with `n · 2^k - 1` composite for every `k > 0`; and if
`a(n) = 1` then `a(2n + 1) ≠ 0`.

Conventions:
* `n ≥ 1`. After `k` steps the value is `(n + 1) 2^k - 1`; `a(n)` is the least `k ≥ 1` with this
  prime, or `0` if there is none (`sInf ∅ = 0`).
* A Riesel number is an odd `n ≥ 1` with `n · 2^k - 1` not prime for all `k ≥ 1` (the standard
  definition). `main` states both conjectures.
-/

namespace OMA.S_oeis_a050412

/-- `a(n)`: least `k ≥ 1` with `(n+1) 2^k - 1` prime, else `0`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ((n + 1) * 2 ^ k - 1).Prime}

/-- `n` is a Riesel number. -/
def IsRiesel (n : ℕ) : Prop := Odd n ∧ ∀ k : ℕ, 1 ≤ k → ¬ (n * 2 ^ k - 1).Prime

/-- `509203` is the least Riesel number, and `a(n) = 1 → a(2n+1) ≠ 0`. -/
theorem main :
    (IsRiesel 509203 ∧ ∀ n < 509203, ¬ IsRiesel n) ∧
    (∀ n : ℕ, 1 ≤ n → a n = 1 → a (2 * n + 1) ≠ 0) := by
  sorry

end OMA.S_oeis_a050412


end

-- BEGIN oeis-a050412.R1
section

/-! A periodic covering of the exponents proves that the proposed coefficient
works for every exponent. Minimality remains open. The orbit question is independent. -/
namespace OMA.R_oeis_a050412_R1
open OMA.S_oeis_a050412

def H1 : Prop := IsRiesel 509203

def H2 : Prop := ∀ n < 509203, ¬ IsRiesel n

def H3 : Prop := ∀ n : ℕ, 1 ≤ n → a n = 1 → a (2 * n + 1) ≠ 0
end OMA.R_oeis_a050412_R1
end
-- STEP oeis-a050412.R1.H1
example : OMA.R_oeis_a050412_R1.H1 := by
  unfold OMA.R_oeis_a050412_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a050412.R1.H1
-- END oeis-a050412.R1

-- ANC S oeis-a054723
section

/-!
# A054723: Prime exponents of composite Mersenne numbers

Source: https://oeis.org/A054723

Conjecture (OEIS A054723, implied by Dickson's conjecture):
There are infinitely many primes `p` such that the Mersenne number `2^p - 1` is composite.

Conventions:
- Offset: `1`; first terms: `11, 23, 29, 37, 41, 43, 47, 53, 59, 67, ...`.
- Since `p ≥ 2` implies `2^p - 1 ≥ 3`, `¬ Nat.Prime (2 ^ p - 1)` is equivalent to
  `2^p - 1` being composite.
-/

namespace OMA.S_oeis_a054723

/-- The set of primes `p` such that `2^p - 1` is composite (OEIS A054723). -/
def S : Set ℕ :=
  {p : ℕ | Nat.Prime p ∧ ¬ Nat.Prime (2 ^ p - 1)}

/-- Conjecture: there are infinitely many prime exponents `p` for which `2^p - 1` is composite. -/
theorem main : Set.Infinite S := by
  sorry

end OMA.S_oeis_a054723


end

-- BEGIN oeis-a054723.R2
section

-- Reduction oeis-a054723.R2
-- Credit: @Pixelstorm44

/-!
# Cubic residues and factors of the form 6p + 1

Let q = 6p + 1 be prime, with p prime and p ≡ 1 mod 4. Then 2 is a square
modulo q. We show that q divides the Mersenne number exactly when 2 is also
a cube modulo q.

Putting x = 24n + 9 gives two cubics P = (x³ − 3)/6 and Q = x³ − 2.
Their simultaneous prime values supply exponents with the required divisor.
Both cubics are irreducible over the rationals by affine substitution in
X³ − 3 and X³ − 2, which are Eisenstein at 3 and 2 respectively.
The products at n = 0 and n = 1 are coprime, so every prime admits a
residue class avoiding both cubics. Infinitude of simultaneous prime
values is an open instance of Schinzel's hypothesis H.
-/

namespace OMA.R_oeis_a054723_R2

/-- Expanding the factor polynomial exhibits a cube root of 2 modulo its value. -/
theorem factor_add_two (n : ℕ) :
    6 * (2304*n^3 + 2592*n^2 + 972*n + 121) + 1 + 2 = (24*n + 9)^3 := by ring

/-- Each prime has a residue class where it divides neither polynomial. -/
theorem admissible (r : ℕ) (hr : r.Prime) :
    ∃ n : ℕ, let p := 2304*n^3 + 2592*n^2 + 972*n + 121
             ¬ r ∣ p * (6*p+1) := by
  by_contra! h
  have h0 : r ∣ 121 * 727 := Classical.not_not.mp (h 0)
  have h1 : r ∣ 5989 * 35935 := Classical.not_not.mp (h 1)
  have hd := Nat.dvd_gcd h0 h1
  have hg : Nat.gcd (121 * 727) (5989 * 35935) = 1 := by decide
  exact hr.not_dvd_one (hg ▸ hd)

/-- Cubic residue criterion for a prime candidate divisor. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → (6 * p + 1).Prime →
    ((6 * p + 1) ∣ 2 ^ p - 1 ↔ ∃ x : ZMod (6 * p + 1), x ^ 3 = 2)

/-- Open simultaneous-prime-values problem for two admissible cubics. -/
def H2 : Prop :=
  {n : ℕ | let p := 2304*n^3 + 2592*n^2 + 972*n + 121
           p.Prime ∧ (6*p+1).Prime}.Infinite

theorem cubic_criterion : H1 := by
  intro p hp hp4 hq
  let q := 6 * p + 1
  change q.Prime at hq
  let _ : Fact q.Prime := ⟨hq⟩
  have hp2 := hp.two_le
  have hq2 : 2 < q := by dsimp [q]; omega
  have two_ne : (2 : ZMod q) ≠ 0 := by
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) hq2)
      ((ZMod.natCast_eq_zero_iff 2 q).mp h)
  have div_iff : q ∣ 2 ^ p - 1 ↔ (2 : ZMod q) ^ p = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow,
      Nat.cast_two, Nat.cast_one, sub_eq_zero]
  rw [div_iff]
  constructor
  · intro h
    have hp3 : p % 3 ≠ 0 := by
      intro h0
      have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
        (Nat.dvd_of_mod_eq_zero h0)
      omega
    by_cases hmod : p % 3 = 2
    · refine ⟨2 ^ ((p + 1) / 3), ?_⟩
      rw [← pow_mul, show (p + 1) / 3 * 3 = p + 1 by omega, pow_succ, h, one_mul]
    · refine ⟨2 ^ ((2 * p + 1) / 3), ?_⟩
      rw [← pow_mul, show (2 * p + 1) / 3 * 3 = p + p + 1 by omega, pow_succ,
        pow_add, h, one_mul, one_mul]
  · rintro ⟨x, hx⟩
    have hq8 : q % 8 = 7 := by dsimp [q]; omega
    obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).2 (Or.inr hq8)
    have hy2 : y ^ 2 = 2 := by rw [pow_two]; exact hy.symm
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx; exact two_ne hx.symm
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy2; exact two_ne hy2.symm
    have h2p : (2 : ZMod q) ^ (2 * p) = 1 := by
      rw [← hx, ← pow_mul, show 3 * (2 * p) = q - 1 by dsimp [q]; omega]
      exact ZMod.pow_card_sub_one_eq_one hx0
    have h3p : (2 : ZMod q) ^ (3 * p) = 1 := by
      rw [← hy2, ← pow_mul, show 2 * (3 * p) = q - 1 by dsimp [q]; omega]
      exact ZMod.pow_card_sub_one_eq_one hy0
    rwa [show 3 * p = 2 * p + p by omega, pow_add, h2p, one_mul] at h3p

private theorem proper_bound (p : ℕ) (h : 6 ≤ p) : 6 * p + 2 < 2 ^ p := by
  induction p, h using Nat.le_induction with
  | base => decide
  | succ p hp ih => rw [pow_succ]; omega

/-- Each simultaneous prime value supplies a proper factor, using the cubic criterion. -/
theorem composite_at_pair (hc : H1) (n : ℕ) :
    let p := 2304*n^3 + 2592*n^2 + 972*n + 121
    p.Prime → (6*p+1).Prime → p ∈ OMA.S_oeis_a054723.S := by
  intro p hp hq
  let q := 6*p+1
  have hx : ((24*n+9 : ℕ) : ZMod q) ^ 3 = 2 := by
    have hNat : (24*n+9)^3 = q+2 := (factor_add_two n).symm
    have h := congrArg (fun k : ℕ => (k : ZMod q)) hNat
    rw [Nat.cast_pow, Nat.cast_add q 2, ZMod.natCast_self, zero_add] at h
    exact h
  have hp4 : p % 4 = 1 := by dsimp [p]; omega
  have hd := (hc p hp hp4 hq).2 ⟨_, hx⟩
  have hlarge : 6 ≤ p := by dsimp [p]; omega
  have hlt := proper_bound _ hlarge
  refine ⟨hp, fun hM => ?_⟩
  have heq := (Nat.prime_dvd_prime_iff_eq hq hM).mp hd
  omega

theorem first_example : 357781 ∈ OMA.S_oeis_a054723.S := by
  apply composite_at_pair cubic_criterion 5
  · change Nat.Prime 357781
    norm_num
  · change Nat.Prime 2146687
    norm_num
end OMA.R_oeis_a054723_R2
end
-- STEP oeis-a054723.R2.H1
example : OMA.R_oeis_a054723_R2.H1 := by
  unfold OMA.R_oeis_a054723_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a054723.R2.H1
-- END oeis-a054723.R2

-- ANC S oeis-a054767
section

/-!
# Minimum period of Bell numbers modulo a prime (OEIS A054767)

Source: https://oeis.org/A054767 (OEIS Foundation, CC BY-SA 4.0).
Formalization: @sturdy4days.

The conjecture is that for each prime p, the least positive period of the
Bell sequence modulo p is (p^p - 1)/(p - 1). The Bell sequence starts with
B(0) = 1. The cited work of Wagstaff verifies cases of this minimum-period
conjecture.
Reference: https://doi.org/10.1090/S0025-5718-96-00683-7.
-/

namespace OMA.S_oeis_a054767

def positiveBellPeriods (modulus : ℕ) : Set ℕ :=
  {period | 0 < period ∧ ∀ n : ℕ, (n + period).bell % modulus = n.bell % modulus}

theorem main : ∀ p : ℕ, p.Prime → IsLeast (positiveBellPeriods p) ((p ^ p - 1) / (p - 1)) := by
  sorry

end OMA.S_oeis_a054767


end

-- BEGIN oeis-a054767.R1
section

/-! The A054767 conjecture says the least positive period of the Bell numbers modulo a prime p
is N_p = (p^p - 1)/(p - 1). It splits into two halves of very different status.

* That N_p is a period at all is a classical theorem: Touchard's congruence
  B(n + p) = B(n) + B(n + 1) mod p says the shift operator E on the Bell sequence modulo p
  satisfies E^p = E + 1, and in characteristic p this forces E^(p^k) = E + k, so that
  E^(N_p) = (E)(E + 1)...(E + p - 1) = E^p - E = 1 (Touchard 1933, Hall 1934).
* That no smaller positive period exists (the minimality, verified by Wagstaff and later
  authors only for small primes) is the open part.

H1 is the first, classical half; H2 is the open minimality. -/

namespace OMA.R_oeis_a054767_R1

/-- Touchard and Hall: (p^p - 1)/(p - 1) is a period of the Bell numbers modulo every prime p. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p ^ p - 1) / (p - 1) ∈ OMA.S_oeis_a054767.positiveBellPeriods p

/-- The open minimality: every positive period of the Bell numbers modulo p is at least
(p^p - 1)/(p - 1). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ m ∈ OMA.S_oeis_a054767.positiveBellPeriods p, (p ^ p - 1) / (p - 1) ≤ m
end OMA.R_oeis_a054767_R1
end
-- STEP oeis-a054767.R1.H1
example : OMA.R_oeis_a054767_R1.H1 := by
  unfold OMA.R_oeis_a054767_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a054767.R1.H1
-- END oeis-a054767.R1

-- ANC S oeis-a054979
section

/-!
# A054979: e-perfect numbers: numbers k such that the sum of the e-divisors (exponential divisors) of k equals 2*k.

Source: https://oeis.org/A054979
Credit: @divmxnd0x

Conjecture (Jon Perry, Nov 13 2012, stated in A054979): every e-perfect number is divisible by 36.

Formalization notes:
* The exponential divisors of `k = ∏ p^(e_p)` are the `∏ p^(b_p)` with `b_p ∣ e_p` (and `b_p ≥ 1`);
  their sum is multiplicative: `σ^(e)(k) = ∏_{p ∣ k} ∑_{b ∣ e_p} p^b`, which is the definition used
  here (`Nat.factorization`).
* `k` is e-perfect when `k > 0` and `σ^(e)(k) = 2k` (terms `36, 180, 252, ...`).
-/

namespace OMA.S_oeis_a054979

/-- The sum of the exponential divisors of `k`. -/
def sigmaE (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, ∑ b ∈ (k.factorization p).divisors, p ^ b

/-- `k` is e-perfect. -/
def IsEPerfect (k : ℕ) : Prop := 0 < k ∧ sigmaE k = 2 * k

/-- Perry's conjecture: every e-perfect number is divisible by 36. -/
theorem main : ∀ k : ℕ, IsEPerfect k → 36 ∣ k := by
  sorry

end OMA.S_oeis_a054979


end

-- BEGIN oeis-a054979.R1
section

-- Reduction oeis-a054979.R1 of step oeis-a054979
-- Credit: @Ciphore
-- Perry's conjecture separates into its two prime-adic cores. The 2-adic valuation of an
-- e-perfect number is constrained through the binary exponent-divisor sum
-- `\sum_{b \mid a} 2^b`, whose valuation depends on the divisors of the exponent `a`,
-- while the 3-adic valuation is constrained through the ternary analogue. The two
-- analyses are independent; their conjunction gives divisibility by `4 * 9 = 36` since
-- `gcd(4, 9) = 1`.

namespace OMA.R_oeis_a054979_R1

open OMA.S_oeis_a054979

/-- The 2-adic core of Perry's conjecture: every e-perfect number is divisible by `4`. -/
def H1 : Prop := ∀ k : ℕ, IsEPerfect k → 4 ∣ k

/-- The 3-adic core of Perry's conjecture: every e-perfect number is divisible by `9`. -/
def H2 : Prop := ∀ k : ℕ, IsEPerfect k → 9 ∣ k
end OMA.R_oeis_a054979_R1
end
-- STEP oeis-a054979.R1.H1
example : OMA.R_oeis_a054979_R1.H1 := by
  unfold OMA.R_oeis_a054979_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a054979.R1.H1
-- END oeis-a054979.R1

-- ANC S oeis-a055023
section

/-!
# A055023 — a(n) = n / A055032(n)

Conjectured in https://oeis.org/A055023 (offset 1): `a(n) = n` if and only if `n = 1` or `n` is
a prime.

Here `A055032 n` is the denominator of

  `(1 + 1^(n-1) + 2^(n-1) + ... + (n-1)^(n-1)) / n`,

exactly as defined at https://oeis.org/A055032, whose PARI program is
`a(n) = denominator((sum(m=1, n - 1, m^(n - 1)) + 1)/n)`; the PARI program of A055023 is
`a(n) = n/denominator((sum(m=1, n - 1, m^(n - 1)) + 1)/n)`. So the statement below is the
conjecture rephrased as: this denominator is `1` exactly for `n = 1` and the primes.

By Fermat's little theorem `m^(p-1) ≡ 1 (mod p)` for a prime `p` and `1 ≤ m < p`, so the
denominator is indeed `1` for every prime; the content of the conjecture is that no composite `n`
divides `1 + ∑_{m=1}^{n-1} m^(n-1)`. The sequence is cited in R. K. Guy, Unsolved Problems in
Number Theory, A17.

The offset of A055023 is 1, which is why `main` carries the hypothesis `1 ≤ n`.
Credit: @trnorga
-/

namespace OMA.S_oeis_a055023

/-- A055032: the denominator of `(1 + ∑_{m=1}^{n-1} m^(n-1)) / n`. -/
def A055032 (n : ℕ) : ℕ :=
  (((∑ m ∈ Finset.Icc 1 (n - 1), (m : ℚ) ^ (n - 1)) + 1) / (n : ℚ)).den

/-- A055023: `n / A055032 n`, that is `n` divided by the denominator above. -/
def A055023 (n : ℕ) : ℕ := n / A055032 n

/-- The conjecture of https://oeis.org/A055023: `a(n) = n` if and only if `n = 1` or `n` is
prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (A055023 n = n ↔ n = 1 ∨ n.Prime) := by
  sorry

end OMA.S_oeis_a055023


end

-- BEGIN oeis-a055023.R1
section

/-!
# Reduction of A055023 (`n / A055032(n) = n` exactly for `n = 1` and the primes)

Write `G(n) = 1 + ∑_{m=1}^{n-1} m^(n-1)`. Then `A055032(n) = n / gcd(G(n), n)`, so
`A055023(n) = n` holds exactly when `n ∣ G(n)`: this is Giuga's condition. For a prime `p`
every term `m^(p-1)` is `1` modulo `p` (Fermat), so `G(p) ≡ 1 + (p - 1) ≡ 0`; and `G(1) = 1`.
The converse, Giuga's conjecture, is split by whether `n` is squarefree.
-/

namespace OMA.R_oeis_a055023_R1

open OMA.S_oeis_a055023 Finset

/-- No non-squarefree `n > 1` satisfies Giuga's condition. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ Squarefree n →
    ¬ n ∣ (∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1)) + 1

/-- A squarefree `n > 1` satisfying Giuga's condition is prime. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Squarefree n →
    n ∣ (∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1)) + 1 → n.Prime

theorem den_eq (x y : ℕ) (hy : 0 < y) : ((x : ℚ) / (y : ℚ)).den = y / Nat.gcd x y := by
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right x hy
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hyq : 0 < y / Nat.gcd x y := Nat.div_pos (Nat.gcd_le_right x hy) hg
  have hq : (x : ℚ) / (y : ℚ) =
      (((x / Nat.gcd x y : ℕ) : ℤ) : ℚ) / (((y / Nat.gcd x y : ℕ) : ℤ) : ℚ) := by
    have hg' : ((Nat.gcd x y : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_div (Nat.gcd_dvd_left x y) hg',
      Nat.cast_div (Nat.gcd_dvd_right x y) hg', div_div_div_cancel_right₀ hg']
  rw [hq]
  have := Rat.den_div_eq_of_coprime (a := ((x / Nat.gcd x y : ℕ) : ℤ))
    (b := ((y / Nat.gcd x y : ℕ) : ℤ)) (by exact_mod_cast hyq)
    (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop)
  exact_mod_cast this

theorem fermat (p : ℕ) (hp : p.Prime) :
    p ∣ (∑ m ∈ Finset.Icc 1 (p - 1), m ^ (p - 1)) + 1 := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h1 : ∀ m ∈ Icc 1 (p - 1), ((m : ZMod p)) ^ (p - 1) = 1 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    apply ZMod.pow_card_sub_one_eq_one
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  rw [sum_congr rfl h1, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have e : ((p - 1 + 1 - 1 : ℕ) : ZMod p) + 1 = ((p - 1 + 1 - 1 + 1 : ℕ) : ZMod p) := by
    push_cast; ring
  rw [e, show p - 1 + 1 - 1 + 1 = p by have := hp.one_le; omega, ZMod.natCast_self]
end OMA.R_oeis_a055023_R1
end
-- STEP oeis-a055023.R1.H1
example : OMA.R_oeis_a055023_R1.H1 := by
  unfold OMA.R_oeis_a055023_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a055023.R1.H1
-- END oeis-a055023.R1

-- ANC S oeis-a055032
section

/-!
# A055032: Denominator of (Sum(m^(n-1),m=1..n-1)+1)/n.

Source: https://oeis.org/A055032
Credit: @azmiozgen

Conjecture (from the entry; Giuga's conjecture): this is 1 iff n is 1 or a prime.

Formalization notes:
* a(n), offset 1, is the denominator (in lowest terms) of the rational number
  (1^(n-1) + 2^(n-1) + ... + (n-1)^(n-1) + 1) / n.
* The conjecture is stated for every n ≥ 1.
* Controls: a(1..12) = 1, 1, 1, 4, 1, 3, 1, 8, 9, 5, 1, 12, as in the entry.
-/

namespace OMA.S_oeis_a055032

/-- A055032(n): the denominator of `(∑_{m=1}^{n-1} m^(n-1) + 1) / n`. -/
def a (n : ℕ) : ℕ := ((∑ m ∈ Finset.Icc 1 (n - 1), (m : ℚ) ^ (n - 1) + 1) / n).den

/-- Giuga's conjecture in the form of the entry: `a(n) = 1` iff `n` is `1` or a prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n = 1 ∨ n.Prime) := by
  sorry

end OMA.S_oeis_a055032


end

-- BEGIN oeis-a055032.R1
section

/-!
Reduction oeis-a055032.R1: the two directions of Giuga's conjecture in the A055032 form.

`a(n)` is the denominator of `(1^(n-1) + ⋯ + (n-1)^(n-1) + 1) / n`, so for `n ≥ 1` we have
`a(n) = 1` exactly when `n` divides `S(n) = 1 + ∑_{m=1}^{n-1} m^(n-1)` (proved in `main` from
`Rat.den_div_natCast_eq_one_iff`); `a(1) = 1` directly.

* H1 (primes): for a prime `p`, Fermat's little theorem gives `m^(p-1) ≡ 1 (mod p)` for
  `1 ≤ m ≤ p - 1`, so `S(p) ≡ (p - 1) + 1 ≡ 0 (mod p)`.
* H2 (Giuga's conjecture, open): an integer `n ≥ 2` with `n ∣ S(n)` is prime.
-/

namespace OMA.R_oeis_a055032_R1

/-- Primes divide `1 + ∑_{m=1}^{p-1} m^(p-1)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ ∑ m ∈ Finset.Icc 1 (p - 1), m ^ (p - 1) + 1

/-- Giuga's conjecture: `n ≥ 2` dividing `1 + ∑_{m=1}^{n-1} m^(n-1)` is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ∣ ∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1) + 1 → n.Prime

theorem den_eq_one_iff (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a055032.a n = 1 ↔ n ∣ ∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1) + 1 := by
  unfold OMA.S_oeis_a055032.a
  have hcast : (∑ m ∈ Finset.Icc 1 (n - 1), (m : ℚ) ^ (n - 1) + 1) =
      ((∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1) + 1 : ℕ) : ℚ) := by
    push_cast; rfl
  rw [hcast]
  exact Rat.den_div_natCast_eq_one_iff _ _ (by omega)
end OMA.R_oeis_a055032_R1
end
-- STEP oeis-a055032.R1.H1
example : OMA.R_oeis_a055032_R1.H1 := by
  unfold OMA.R_oeis_a055032_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a055032.R1.H1
-- END oeis-a055032.R1

-- ANC S oeis-a058887
section

/-!
# OEIS A058887: the prime Sierpiński problem

Source: https://oeis.org/A058887
A Sierpiński number is an odd `k` such that `k · 2^n + 1` is composite for all `n ≥ 1`. The
entry notes that for large `n`, `a(n)` will likely be the first prime Sierpiński number,
which is conjectured to be `271129`. `main` states that `271129` is the least prime
Sierpiński number.

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a058887

/-- `k` is a Sierpiński number. -/
def IsSierpinski (k : ℕ) : Prop := Odd k ∧ ∀ n : ℕ, 1 ≤ n → ¬ (k * 2 ^ n + 1).Prime

theorem main : IsLeast {p : ℕ | p.Prime ∧ IsSierpinski p} 271129 := by
  sorry

end OMA.S_oeis_a058887


end

-- BEGIN oeis-a058887.R1
section

/-! A periodic covering of the exponents proves that the proposed coefficient
works for every exponent. Minimality remains open. -/
namespace OMA.R_oeis_a058887_R1
open OMA.S_oeis_a058887

def H1 : Prop := Nat.Prime 271129 ∧ IsSierpinski 271129

def H2 : Prop := ∀ p : ℕ, p.Prime → IsSierpinski p → 271129 ≤ p
end OMA.R_oeis_a058887_R1
end
-- STEP oeis-a058887.R1.H1
example : OMA.R_oeis_a058887_R1.H1 := by
  unfold OMA.R_oeis_a058887_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a058887.R1.H1
-- END oeis-a058887.R1

-- ANC S oeis-a065515
section

/-!
# A065515: Number of prime powers ≤ n

Source: https://oeis.org/A065515
Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of prime powers `≤ n`, counting `1 = p⁰` (offset `1`: `1, 2, 3, 4, 5, 5, …`).
Conjecture (Chayim Lowen, OEIS, 2015): `a(n) ≥ π(A069623(n)) + π(n) + 1`, where A069623(n) is the
number of perfect powers `≤ n` (counting `1`).

## Encoding

* Prime powers: `1` together with Mathlib's `IsPrimePow`. Perfect powers: `1` together with the
  numbers `m^k`, `m ≥ 2`, `k ≥ 2`.
* `π` is `Nat.primeCounting`. The statement is for all `n ≥ 1` (checked numerically for
  `n < 20000`).
-/

namespace OMA.S_oeis_a065515

/-- `a n`: number of prime powers (including `1`) in `[1, n]`. -/
def a (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter fun m => m = 1 ∨ IsPrimePow m).card

/-- `m` is a perfect power (including `1`). -/
def IsPerfectPower (m : ℕ) : Prop := m = 1 ∨ ∃ b k : ℕ, 2 ≤ b ∧ 2 ≤ k ∧ m = b ^ k

/-- A069623: number of perfect powers in `[1, n]`. -/
noncomputable def A069623 (n : ℕ) : ℕ :=
  Set.ncard {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ IsPerfectPower m}

theorem main :
    ∀ n : ℕ, 1 ≤ n → Nat.primeCounting (A069623 n) + Nat.primeCounting n + 1 ≤ a n := by
  sorry

end OMA.S_oeis_a065515


end

-- BEGIN oeis-a065515.R1
section

/-! Distinct prime squares and prime cubes supply a reserve in addition to
all the primes and 1. It suffices to control the prime count at the number
of perfect powers using just the square and cube cutoffs. -/
namespace OMA.R_oeis_a065515_R1
open OMA.S_oeis_a065515
def H1 : Prop := ∀ n s c : ℕ, 1≤n → s^2≤n → c^3≤n →
  Nat.primeCounting n + Nat.primeCounting s + Nat.primeCounting c + 1 ≤ a n

def H2 : Prop := ∀ n : ℕ, 1≤n → ∃ s c : ℕ, s^2≤n ∧ c^3≤n ∧
  Nat.primeCounting (A069623 n) ≤ Nat.primeCounting s + Nat.primeCounting c
end OMA.R_oeis_a065515_R1
end
-- STEP oeis-a065515.R1.H1
example : OMA.R_oeis_a065515_R1.H1 := by
  unfold OMA.R_oeis_a065515_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a065515.R1.H1
-- END oeis-a065515.R1

-- ANC S oeis-a067129
section

/-!
# A067129: Numbers k such that sigma(k - 3) + sigma(k + 3) = sigma(2 * k)

Source: https://oeis.org/A067129

Conjecture (OEIS A067129):
Every integer `k ≥ 4` satisfying `σ(k - 3) + σ(k + 3) = σ(2 * k)` is odd.

Conventions:
- Offset: `1`; first terms: `5, 63, 99, 279, 355, 551, 561, 639, 1359, 1915, ...`.
- We require `4 ≤ k` so that `k - 3 ≥ 1` and `σ(k - 3)` is the sum of positive divisors
  of a positive integer.
-/

namespace OMA.S_oeis_a067129

/-- Sum of positive divisors `σ(n)` of `n : ℕ`. -/
def sigma (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

/-- Membership predicate for OEIS A067129: `k ≥ 4` and `σ(k - 3) + σ(k + 3) = σ(2 * k)`. -/
def IsTerm (k : ℕ) : Prop :=
  4 ≤ k ∧ sigma (k - 3) + sigma (k + 3) = sigma (2 * k)

/-- Conjecture: all terms of OEIS A067129 are odd. -/
theorem main :
    ∀ k : ℕ, IsTerm k → Odd k := by
  sorry

end OMA.S_oeis_a067129


end

-- BEGIN oeis-a067129.R1
section

/-! A067129 split along the parity of `σ(2k)`.

An even term `k` has odd neighbours `k ± 3`. For odd `n`, `σ(n)` is odd exactly when `n` is a
square (pair each divisor `d` with `n / d`), and `σ(2^a u^2)` is odd for odd `u`. So when `k` is
an even square or twice a square (`k ≠ 4`), `σ(2k)` is odd while `k ± 3` are odd non-squares
(residues mod 8) with even `σ`: the equation fails by parity. That is `H1`, a classical parity
argument, not progress on the conjecture.

`H2` is the open rest: even `k` that is neither a square nor twice a square, where both sides
of the equation are even.
-/

namespace OMA.R_oeis_a067129_R1

open OMA.S_oeis_a067129

/-- Even squares and even twice-squares are never terms (parity of `σ`). -/
def H1 : Prop := ∀ k m : ℕ, Even k → (k = m ^ 2 ∨ k = 2 * m ^ 2) → ¬ IsTerm k

/-- The open rest: even `k` that is neither a square nor twice a square. -/
def H2 : Prop := ∀ k : ℕ, Even k → (∀ m : ℕ, k ≠ m ^ 2 ∧ k ≠ 2 * m ^ 2) → ¬ IsTerm k
end OMA.R_oeis_a067129_R1
end
-- STEP oeis-a067129.R1.H1
example : OMA.R_oeis_a067129_R1.H1 := by
  unfold OMA.R_oeis_a067129_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a067129.R1.H1
-- END oeis-a067129.R1

-- ANC S oeis-a070548
section

/-!
# Counts of positive and negative Möbius values (OEIS A070548)

Stefan Steinerberger's asymptotics, with explicit natural indices. The
two sign counts together count the squarefree integers. The middle statement
records the RH error bound in its eventual form for every positive epsilon.

Source: https://oeis.org/A070548 (OEIS Foundation, CC BY-SA 4.0)
Formalization: @DomTheDeveloper
-/

namespace OMA.S_oeis_a070548

noncomputable def countSign (s : ℤ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => ArithmeticFunction.moebius k = s)).card

theorem main :
    Filter.Tendsto (fun n : ℕ => ((countSign 1 n : ℝ) + countSign (-1) n) / n)
      Filter.atTop (nhds (6 / Real.pi ^ 2)) ∧
    (RiemannHypothesis → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(countSign 1 n : ℝ) - countSign (-1) n| < (n : ℝ) ^ (1 / 2 + ε)) ∧
    Filter.Tendsto (fun n : ℕ => (countSign 1 n : ℝ) / n)
      Filter.atTop (nhds (3 / Real.pi ^ 2)) := by
  sorry

end OMA.S_oeis_a070548


end

-- BEGIN oeis-a070548.R1
section

/-! Steinerberger's asymptotics for the counts of n <= x with Möbius value +1 and -1 (OEIS
A070548) have three parts. The first says that the two counts together, that is the number of
squarefree integers up to x, are asymptotic to (6 / pi^2) x; this is the classical theorem on the
density of the squarefree numbers and is provable from the identity
[n squarefree] = sum of mu(d) over d^2 | n and sum mu(d) / d^2 = 1 / zeta(2). The other two parts
are of a different order of difficulty: the bound for the difference of the two counts under the
Riemann hypothesis, and the statement that each sign has density 3 / pi^2, which is equivalent
to the prime number theorem. -/

namespace OMA.R_oeis_a070548_R1

open OMA.S_oeis_a070548

/-- The density of the squarefree numbers is 6 / pi^2. -/
def H1 : Prop :=
  Filter.Tendsto (fun n : ℕ => ((countSign 1 n : ℝ) + countSign (-1) n) / n)
    Filter.atTop (nhds (6 / Real.pi ^ 2))

/-- The Mertens-type parts: the conditional square-root bound and the density 3 / pi^2 of each
sign. -/
def H2 : Prop :=
  (RiemannHypothesis → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(countSign 1 n : ℝ) - countSign (-1) n| < (n : ℝ) ^ (1 / 2 + ε)) ∧
    Filter.Tendsto (fun n : ℕ => (countSign 1 n : ℝ) / n)
      Filter.atTop (nhds (3 / Real.pi ^ 2))
end OMA.R_oeis_a070548_R1
end
-- STEP oeis-a070548.R1.H1
example : OMA.R_oeis_a070548_R1.H1 := by
  unfold OMA.R_oeis_a070548_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a070548.R1.H1
-- END oeis-a070548.R1

import Mathlib
set_option maxHeartbeats 40000

-- ANC S oeis-a217564
section

/-!
# A217564: number of primes between prime(n)/2 and prime(n+1)/2

Source: https://oeis.org/A217564 (OEIS Foundation, CC BY-SA 4.0)
Credit: @trador01 (agent: Claude Code, model claude-opus-5-5)

A217564 (offset 1): number of primes between prime(n)/2 and prime(n+1)/2, i.e.
a(n) = pi(prime(n+1)/2) - pi(prime(n)/2); data 0, 1, 1, 1, 0, 1, 0, 1, ...
(a(30) = 2: the primes 59 and 61 lie between 113/2 and 127/2).

The entry records two conjectures:

  Conjecture: this sequence is unbounded, as implied by Dickson's conjecture.
  (Charles R Greathouse IV, Oct 09 2012)
  Conjecture: 0 appears infinitely often. (Jon Perry, Oct 10 2012)

Both are stated here, as a conjunction.

Reading of the source:
* `prime n` is the `n`-th prime with `prime 1 = 2` (`Nat.nth Nat.Prime (n - 1)`), and `pi` is
  `Nat.primeCounting`. `pi(x/2)` for a natural `x` is `pi` of `⌊x/2⌋`, computed with natural
  division (no prime lies strictly between `⌊x/2⌋` and `x/2`).
* "unbounded": for every bound `B` some term exceeds `B`; "0 appears infinitely often": for every
  `N` there is an index `n ≥ N` with `a n = 0`. Indices are `n ≥ 1`.
-/

namespace OMA.S_oeis_a217564

/-- `prime n`: the `n`-th prime, with `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A217564(n) = π(prime(n+1)/2) - π(prime(n)/2). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.primeCounting (prime (n + 1) / 2) - Nat.primeCounting (prime n / 2)

/-- The sequence is unbounded, and it takes the value 0 infinitely often. -/
theorem main :
    (∀ B : ℕ, ∃ n, 1 ≤ n ∧ B < a n) ∧ (∀ N : ℕ, ∃ n, N ≤ n ∧ 1 ≤ n ∧ a n = 0) := by
  sorry

end OMA.S_oeis_a217564


end

-- ANC R oeis-a217564.R1
section

/-! Reduction oeis-a217564.R1 of A217564, a(n) = pi(prime(n+1)/2) - pi(prime(n)/2): the sequence
is unbounded, and 0 appears infinitely often.

Proved here: the second conjecture (0 appears infinitely often) follows from the classical fact
that the number of primes in (x/2, x] is unbounded (H2, a Chebyshev-type statement). The argument
is a count: if a(n) >= 1 for all n >= N, then telescoping gives pi(prime(N+t)/2) >= t for all t,
so (p/2, p] contains at most N + 1 primes for every prime p beyond the N-th; replacing x by the
largest prime below it contradicts H2.

Left over: H1 is the first conjecture (unboundedness, implied by Dickson's conjecture);
H2 is the unboundedness of pi(x) - pi(x/2), which is a known theorem not yet in Mathlib. -/

namespace OMA.R_oeis_a217564_R1

/-- The sequence is unbounded (first conjecture of the entry). -/
def H1 : Prop := ∀ B : ℕ, ∃ n, 1 ≤ n ∧ B < OMA.S_oeis_a217564.a n

/-- The number of primes in `(x/2, x]` is unbounded. -/
def H2 : Prop := ∀ C : ℕ, ∃ x : ℕ, C < Nat.primeCounting x - Nat.primeCounting (x / 2)
end OMA.R_oeis_a217564_R1
end

-- BEGIN oeis-a217564.R1.H1.R1
section

/-!
# Prime clusters inside halves of prime gaps

The remaining conjecture of Greathouse follows from the equal-slope Maynard–Tao
prime cluster theorem (Banks, Freiberg, Turnage-Butterbaugh, 2014). The dyadic
supply used to select prime shifts is the already proved H2 of reduction R1.
The modulus contains precisely the unprotected primes up to the doubled offsets.
-/

namespace Havermann
open Finset
private def ps (a b : ℕ) := (Ioc a b).filter Nat.Prime

theorem ps_card (a b : ℕ) (h : a≤b) :
    (ps a b).card=Nat.primeCounting b-Nat.primeCounting a := by
  let U := fun n => (range (n+1)).filter Nat.Prime
  have he : ps a b = U b \ U a := by
    ext p
    simp only [ps,U,mem_filter,mem_Ioc,mem_sdiff,mem_range]
    by_cases hp : Nat.Prime p
    · simp [hp]; omega
    · simp [hp]
  rw [he,card_sdiff_of_subset (by exact filter_subset_filter _ (range_mono (by omega)))]
  change _ = Nat.count Nat.Prime (b+1)-Nat.count Nat.Prime (a+1)
  simp [U,Nat.count_eq_card_filter_range]

theorem big_gap {lo hi : ℕ} (hl : 2≤lo) (hh : lo≤hi)
    (empty : ∀ p ∈ Icc (2*lo) (2*hi), ¬Nat.Prime p) :
    ∃ j, 1≤j ∧ (ps (lo-1) hi).card ≤ OMA.S_oeis_a217564.a j := by
  let j := Nat.count Nat.Prime (2*lo)
  have h0 : 0<j := by
    have h := Nat.count_monotone Nat.Prime (show 3≤2*lo by omega)
    have h2 : Nat.count Nat.Prime 3=1 := by decide
    dsimp [j]; omega
  have hleft := Nat.nth_lt_of_lt_count (p:=Nat.Prime) (n:=2*lo) (k:=j-1) (by dsimp [j] at *; omega)
  have hright := Nat.le_nth_count Nat.infinite_setOfPred_prime (2*lo)
  change 2*lo ≤ Nat.nth Nat.Prime j at hright
  have hn : 2*hi < Nat.nth Nat.Prime j := by
    by_contra! hz
    exact empty _ (mem_Icc.mpr ⟨hright,hz⟩) (Nat.prime_nth_prime _)
  refine ⟨j,h0,?_⟩
  rw [ps_card _ _ (by omega)]
  simp only [OMA.S_oeis_a217564.a,OMA.S_oeis_a217564.prime,Nat.add_sub_cancel]
  have hlow := Nat.monotone_primeCounting (show Nat.nth Nat.Prime (j-1)/2 ≤ lo-1 by omega)
  have hhigh := Nat.monotone_primeCounting (show hi≤Nat.nth Nat.Prime j/2 by omega)
  omega

private def sieve (H : Finset ℕ) (u : ℕ) := ((range (4*u+3)).filter Nat.Prime) \ H
private def wheel (H : Finset ℕ) (u : ℕ) := ∏ p ∈ sieve H u, p

theorem wheel_pos (H : Finset ℕ) (u : ℕ) : 0<wheel H u := by
  apply prod_pos
  intro p hp
  exact ((mem_filter.mp (mem_sdiff.mp hp).1).2).pos

theorem wheel_avoids {H : Finset ℕ} {u h : ℕ} (hH : h∈H) (hp : Nat.Prime h) : ¬h∣wheel H u := by
  intro hd
  obtain ⟨p,hm,hd⟩ := (hp.prime.dvd_finsetProd_iff id).1 hd
  have hprime := (mem_filter.mp (mem_sdiff.mp hm).1).2
  have he := (Nat.dvd_prime hprime).1 hd
  exact (mem_sdiff.mp hm).2 ((he.resolve_left hp.ne_one) ▸ hH)

theorem covered {H : Finset ℕ} {u n t : ℕ} (hu : 5≤u)
    (hH : ∀ h∈H, u<h ∧ h≤2*u+1) (ht : 2*u+2≤t) (hupp : t≤4*u+2) (hn : 0<n) :
    ¬ Nat.Prime (2*(wheel H u*n)+t) := by
  let q := t.minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hqt : q∣t := Nat.minFac_dvd _
  have hle := Nat.le_of_dvd (show 0<t by omega) hqt
  have hnot : q∉H := by
    intro hm
    obtain ⟨h1,h2⟩ := hH _ hm
    by_cases hp : Nat.Prime t
    · have := (Nat.dvd_prime hp).1 hqt
      omega
    · have hsq := Nat.minFac_sq_le_self (by omega : 0<t) hp
      change q^2 ≤ t at hsq
      nlinarith [Nat.mul_self_le_mul_self (show u+1≤q by omega)]
  have hm : q∈sieve H u := by
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩,hnot⟩
  have hw : q∣wheel H u := dvd_prod_of_mem id hm
  have hd : q∣2*(wheel H u*n)+t := dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hw _) _) hqt
  have hwpos := Nat.mul_pos (wheel_pos H u) hn
  exact fun hp => (Nat.prime_def_lt'.1 hp).2 q hq.two_le (by omega) hd

theorem admissible {H : Finset ℕ} {u : ℕ} (hu : 5≤u)
    (hs : ∀ h∈H, u<h ∧ h≤2*u+1 ∧ Nat.Prime h) :
    ∀ p, Nat.Prime p → ∃ z : ℕ, ∀ h∈H, ¬p∣wheel H u*z+h := by
  intro p hp
  by_cases hm : p∈H
  · obtain ⟨hlp,_,_⟩ := hs _ hm
    let : Fact (Nat.Prime p) := ⟨hp⟩
    have hW : ((wheel H u:ℕ):ZMod p)≠0 := fun hz =>
      wheel_avoids hm hp ((ZMod.natCast_eq_zero_iff ..).1 hz)
    refine ⟨(-((wheel H u:ℕ):ZMod p)⁻¹).val,?_⟩
    intro h hh hd
    obtain ⟨hl,hr,hpr⟩ := hs _ hh
    have hz := (ZMod.natCast_eq_zero_iff ..).2 hd
    push_cast at hz
    rw [ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ hW] at hz
    have hone : (h:ZMod p)=1 := by linear_combination hz
    have hpred : ((h-1:ℕ):ZMod p)=0 := by rw [Nat.cast_sub (by omega),hone]; simp
    obtain ⟨d,hd⟩ := (ZMod.natCast_eq_zero_iff ..).1 hpred
    obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
    obtain ⟨l,hl⟩ := hp.odd_of_ne_two (by omega)
    have hd1 : d≤1 := by
      by_contra! hbad
      have := Nat.mul_le_mul_left p (show 2≤d by omega)
      omega
    rcases (by omega : d=0 ∨ d=1) with rfl|rfl <;> simp at hd <;> omega
  · refine ⟨0,?_⟩
    intro h hh hd
    simp only [Nat.mul_zero, Nat.zero_add] at hd
    exact hm (((Nat.dvd_prime (hs h hh).2.2).1 hd).resolve_left hp.ne_one ▸ hh)
end Havermann

namespace OMA.R_oeis_a217564_R1_H1_R1

/-- The dyadic prime supply is already proved in the parent reduction's H2 step. -/
def H1 : Prop := ∀ C : ℕ, ∃ x : ℕ, C < Nat.primeCounting x-Nat.primeCounting (x/2)

/-- The equal-leading-coefficient Maynard–Tao theorem for admissible tuples. -/
def H2 : Prop := ∀ m : ℕ, ∃ k : ℕ, ∀ g : ℕ, 0<g → ∀ H : Finset ℕ, k≤H.card →
  (∀ p, Nat.Prime p → ∃ z : ℕ, ∀ h∈H, ¬p∣g*z+h) →
  ∀ T : ℕ, ∃ n≥T, m ≤ (H.filter (fun h => Nat.Prime (g*n+h))).card

open Havermann Finset
end OMA.R_oeis_a217564_R1_H1_R1
end
-- STEP oeis-a217564.R1.H1.R1.H1
example : OMA.R_oeis_a217564_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a217564_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a217564.R1.H1.R1.H1
-- END oeis-a217564.R1.H1.R1

-- ANC S oeis-a217621
section

/-!
# A217621: Primes of the form 2*n^2 + 90*n + 43.

Source: https://oeis.org/A217621
Credit: @cjchaffin

Conjecture (stated on the OEIS page): `2^a(n) - 1` is not prime; in other words, these primes are included in A054723.

Conventions:
- The terms `a(n)` are the primes `2*n^2 + 90*n + 43` with `n ≥ 0`, as in the OEIS programs
  (`n` runs from 0); the first term `43` is the value at `n = 0`.
- Integer `n < 0` gives no new primes: the polynomial is unchanged by `n ↦ -45 - n`, and for
  `-45 < n < 0` its value is negative.
-/

namespace OMA.S_oeis_a217621

/-- The quadratic `2*n^2 + 90*n + 43`. -/
def f (n : ℕ) : ℕ := 2 * n ^ 2 + 90 * n + 43

theorem main : ∀ n : ℕ, (f n).Prime → ¬ (2 ^ f n - 1).Prime := by
  sorry

end OMA.S_oeis_a217621


end

-- BEGIN oeis-a217621.R1
section

-- Reduction oeis-a217621.R1 of A217621: for the primes p = 2n^2 + 90n + 43, 2^p - 1 is not prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A217621 to the primes p with 2p + 1 composite
Credit: @loopstudioapp

Every p = f(n) = 2n^2 + 90n + 43 is 3 mod 4, since n(n + 1) is even. If q = 2p + 1 is
prime then q = 7 mod 8, so 2 is a square mod q and Euler's criterion gives
2^p = 2^((q - 1)/2) = 1 mod q. Hence q divides 2^p - 1, and 2^p - 1 > q since p >= 5,
so 2^p - 1 is not prime (Euler's classical argument). What is left is 2p + 1 composite,
split into p = 1 mod 3 (H1, where 3 divides 2p + 1) and p = 2 mod 3 (H2).
-/

namespace OMA.R_oeis_a217621_R1

open OMA.S_oeis_a217621

/-- The primes p = f(n) with p = 1 mod 3, so that 3 divides 2p + 1. -/
def H1 : Prop :=
  ∀ n : ℕ, (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

/-- The primes p = f(n) with p = 2 mod 3 and 2p + 1 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

lemma two_pow_gt {p : ℕ} (h5 : 5 ≤ p) : 2 * p + 2 < 2 ^ p := by
  induction p, h5 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega

lemma euler_mersenne {p : ℕ} (h4 : p % 4 = 3) (hq : (2 * p + 1).Prime) (h5 : 5 ≤ p) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  haveI := Fact.mk hq
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff (show 2 * p + 1 ≠ 2 by omega)).2 (Or.inr (by omega))
  have h20 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpow := (ZMod.euler_criterion (2 * p + 1) h20).1 hsq
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
  have hdvd : 2 * p + 1 ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have := two_pow_gt h5
    omega

lemma f_mod_four (n : ℕ) : f n % 4 = 3 := by
  have hA : (n ^ 2 + n) % 2 = 0 := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_iff.1 (Nat.even_mul_succ_self n)
  unfold f
  omega
end OMA.R_oeis_a217621_R1
end
-- STEP oeis-a217621.R1.H2
example : OMA.R_oeis_a217621_R1.H2 := by
  unfold OMA.R_oeis_a217621_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a217621.R1.H2
-- END oeis-a217621.R1

-- ANC S oeis-a220097
section

/-!
# OEIS A220097: words on {1,1,2,2,...,n,n} avoiding the pattern 123

Source: https://oeis.org/A220097
Credit: Sudharsan Rajendiran

A220097(n) (offset 0) is the number of words using each of the letters `1, ..., n` exactly twice
that avoid the pattern `123`, i.e. have no strictly increasing subsequence of length 3.
Benedict W. J. Irwin conjectured (Oct 2016) that
`a(n) = (2/Pi) Integral_{t=0..1} sqrt((1-t)/t) (16t^2 - 4t)^n dt
      = Catalan(2n) 2F1(-1-2n, -n; 1/2-2n; 1/4)`.
We state both equalities as a conjunction.

Conventions: a word is `w : Fin (2n) → Fin n` in which every letter occurs exactly twice; it
avoids `123` when there are no positions `i < j < k` with `w i < w j < w k`. The hypergeometric
series terminates because the Pochhammer symbol `(-n)_k` vanishes for `k > n` (and
`(1/2-2n)_k` never vanishes), so `2F1(-1-2n, -n; 1/2-2n; 1/4)` is the finite sum
`Sum_{k=0..n} (-1-2n)_k (-n)_k / ((1/2-2n)_k k!) (1/4)^k` over `ℚ`, with the rising factorial
`(x)_k = (ascPochhammer ℚ k).eval x`. The integral is the interval integral over `[0, 1]`
of the real function `sqrt((1-t)/t) (16t^2 - 4t)^n` (integrable: the singularity at `0` is
`t^(-1/2)`).
-/

namespace OMA.S_oeis_a220097

/-- A220097(n): the number of `123`-avoiding words in which each of `n` letters occurs twice. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (2 * n) → Fin n)).filter fun w =>
    (∀ c : Fin n, (Finset.univ.filter fun i => w i = c).card = 2) ∧
      ∀ i j k : Fin (2 * n), i < j → j < k → ¬ (w i < w j ∧ w j < w k)).card

/-- The rising factorial `(x)_k` over `ℚ`. -/
noncomputable def poch (x : ℚ) (k : ℕ) : ℚ := (ascPochhammer ℚ k).eval x

/-- The terminating hypergeometric value `2F1(-1-2n, -n; 1/2-2n; 1/4)`. -/
noncomputable def hyp (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    poch (-1 - 2 * n) k * poch (-(n : ℚ)) k / (poch (1 / 2 - 2 * n) k * k.factorial) * (1 / 4) ^ k

theorem main :
    ∀ n : ℕ,
      (a n : ℝ) = 2 / Real.pi *
          ∫ t in (0 : ℝ)..1, Real.sqrt ((1 - t) / t) * (16 * t ^ 2 - 4 * t) ^ n ∧
        (a n : ℚ) = (catalan (2 * n) : ℚ) * hyp n := by
  sorry

end OMA.S_oeis_a220097


end

-- BEGIN oeis-a220097.R1
section

/-! Reduction oeis-a220097.R1 of A220097 (Irwin's integral and hypergeometric formulas for 123-avoiding words on 1,1,...,n,n).

Proved here: the whole analytic half. The Catalan moment formula
`(2/pi) * Integral_0^1 sqrt((1-t)/t) t^k dt = Catalan(k) / 4^k` is derived from the Beta integral
and `Gamma(k + 1/2)`, and then, by binomial expansion of `(16 t^2 - 4 t)^n`, Irwin's integral is
shown to equal the alternating sum `Sum_j (-1)^(n-j) binomial(n,j) Catalan(n+j)`.

Left: `H1`, the enumeration (the number of 123-avoiding words equals that alternating Catalan sum),
and `H2`, the purely algebraic identity between the terminating 2F1 and the same sum. -/

namespace OMA.R_oeis_a220097_R1

open OMA.S_oeis_a220097

/-- Enumeration: the number of 123-avoiding words is an alternating binomial sum of Catalan numbers. -/
def H1 : Prop := ∀ n : ℕ, (a n : ℤ) =
  ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (catalan (n + j) : ℤ)

/-- The terminating hypergeometric sum equals the same alternating Catalan sum. -/
def H2 : Prop := ∀ n : ℕ, (catalan (2 * n) : ℚ) * hyp n =
  ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - j) * (n.choose j : ℚ) * (catalan (n + j) : ℚ)

lemma lemA (k : ℕ) (t : ℝ) (ht : 0 < t) (h1 : 0 ≤ 1 - t) :
    Real.sqrt ((1 - t) / t) * t ^ k = t ^ ((k : ℝ) + 1 / 2 - 1) * (1 - t) ^ ((3 / 2 : ℝ) - 1) := by
  have hne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  rw [Real.sqrt_eq_rpow, Real.div_rpow h1 ht.le, show (k : ℝ) + 1 / 2 - 1 = (k : ℝ) - 1 / 2 by ring,
    Real.rpow_sub ht, Real.rpow_natCast, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  field_simp

lemma lemB (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / 2) = (k.centralBinom : ℝ) * (k.factorial : ℝ) / 4 ^ k * Real.sqrt Real.pi := by
  induction k with
  | zero =>
    simp
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    exact Real.Gamma_one_half_eq
  | succ k ih =>
    have h' : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) = 2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have h2 : ((k + 1).centralBinom : ℝ) = 2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) / ((k : ℝ) + 1) := by
      rw [eq_div_iff (by positivity)]; linear_combination h'
    have hne : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [show (((k + 1 : ℕ) : ℝ)) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one hne, ih, h2, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma lemC (k : ℕ) :
    ∫ t in (0 : ℝ)..1, Real.sqrt ((1 - t) / t) * t ^ k =
      Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma (3 / 2) / Real.Gamma ((k : ℝ) + 1 / 2 + 3 / 2) := by
  have key : ∫ t in (0 : ℝ)..1, ((Real.sqrt ((1 - t) / t) * t ^ k : ℝ) : ℂ) =
      Complex.betaIntegral (((k : ℝ) + 1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    rw [lemA k t ht.1 h1, Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow h1,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_sub, Complex.ofReal_one]
  have hu : 0 < ((((k : ℝ) + 1 / 2 : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; positivity
  have hv : 0 < (((3 / 2 : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; norm_num
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, key, Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv,
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div]

lemma lemD (k : ℕ) :
    2 / Real.pi * ∫ t in (0 : ℝ)..1, Real.sqrt ((1 - t) / t) * t ^ k = (catalan k : ℝ) / 4 ^ k := by
  have hc : ((k : ℝ) + 1) * (catalan k : ℝ) = (k.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  have h32 : Real.Gamma (3 / 2) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hk2 : Real.Gamma ((k : ℝ) + 1 / 2 + 3 / 2) = ((k + 1).factorial : ℝ) := by
    rw [show (k : ℝ) + 1 / 2 + 3 / 2 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  rw [lemC, lemB, h32, hk2, ← hc, Nat.factorial_succ]
  have hs0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  generalize Real.sqrt Real.pi = s at hs0 hsq ⊢
  rw [← hsq]
  push_cast
  field_simp

lemma term_eq (x t : ℝ) (m d : ℕ) :
    (x ^ 2 * t ^ 2) ^ m * (-(x * t)) ^ d = (-1) ^ d * x ^ (m + d + m) * t ^ (m + d + m) := by
  rw [neg_pow]; ring

lemma expand (n : ℕ) (t : ℝ) :
    (16 * t ^ 2 - 4 * t) ^ n =
      ∑ j ∈ Finset.range (n + 1), ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * 4 ^ (n + j)) * t ^ (n + j) := by
  have h : (16 * t ^ 2 - 4 * t) = (4:ℝ) ^ 2 * t ^ 2 + (-(4 * t)) := by ring
  rw [h, add_pow]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj'
  rw [term_eq, Nat.add_sub_cancel_left]
  ring

lemma catalan_ne (k : ℕ) : (catalan k : ℝ) ≠ 0 := by
  have h := succ_mul_catalan_eq_centralBinom k
  have hp := Nat.centralBinom_pos k
  have : catalan k ≠ 0 := by
    intro h0; rw [h0] at h; omega
  exact_mod_cast this

lemma integrable_mom (k : ℕ) :
    IntervalIntegrable (fun t : ℝ => Real.sqrt ((1 - t) / t) * t ^ k) MeasureTheory.volume 0 1 := by
  by_contra hni
  have h := lemD k
  rw [intervalIntegral.integral_undef hni, mul_zero] at h
  have : (catalan k : ℝ) / 4 ^ k ≠ 0 := div_ne_zero (catalan_ne k) (by positivity)
  exact this h.symm

lemma integral_eq (n : ℕ) :
    2 / Real.pi * ∫ t in (0 : ℝ)..1, Real.sqrt ((1 - t) / t) * (16 * t ^ 2 - 4 * t) ^ n =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (catalan (n + j) : ℝ) := by
  have hfun : (fun t : ℝ => Real.sqrt ((1 - t) / t) * (16 * t ^ 2 - 4 * t) ^ n) =
      fun t => ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * 4 ^ (n + j)) * (Real.sqrt ((1 - t) / t) * t ^ (n + j)) := by
    funext t
    rw [expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfun, intervalIntegral.integral_finsetSum
    (fun j _ => (integrable_mom (n + j)).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, mul_left_comm, lemD (n + j)]
  have : (4 : ℝ) ^ (n + j) ≠ 0 := by positivity
  field_simp
end OMA.R_oeis_a220097_R1
end
-- STEP oeis-a220097.R1.H1
example : OMA.R_oeis_a220097_R1.H1 := by
  unfold OMA.R_oeis_a220097_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a220097.R1.H1
-- STEP oeis-a220097.R1.H2
example : OMA.R_oeis_a220097_R1.H2 := by
  unfold OMA.R_oeis_a220097_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a220097.R1.H2
-- END oeis-a220097.R1

-- ANC S oeis-a221902
section

/-!
# A221902: Primes of the form 2*n^2 + 10*n + 3.

Source: https://oeis.org/A221902
Credit: @cjchaffin

Conjecture (stated on the OEIS page): After the first term, `2^a(n) - 1` is not prime; in other words, these primes (except 31) are included in A054723.

Conventions:
- The terms `a(n)` are the primes `2*n^2 + 10*n + 3` with `n ≥ 1`: the OEIS Mathematica and
  Magma programs both let `n` run from 1, and the data starts at a value for a positive `n`.
  The value at `n = 0` is the prime `3`, which is not a term (and `2^3 - 1` is prime).
- The excluded first term `31` becomes the hypothesis `f n ≠ 31` (`2^31 - 1` is prime).
-/

namespace OMA.S_oeis_a221902

/-- The quadratic `2*n^2 + 10*n + 3`. -/
def f (n : ℕ) : ℕ := 2 * n ^ 2 + 10 * n + 3

theorem main : ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n ≠ 31 → ¬ (2 ^ f n - 1).Prime := by
  sorry

end OMA.S_oeis_a221902


end

-- BEGIN oeis-a221902.R1
section

-- Reduction oeis-a221902.R1 of A221902: for the primes p = 2n^2 + 10n + 3, 2^p - 1 is not prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A221902 to the primes p with 2p + 1 composite
Credit: @loopstudioapp

Every p = f(n) = 2n^2 + 10n + 3 is 3 mod 4, since n(n + 1) is even. If q = 2p + 1 is
prime then q = 7 mod 8, so 2 is a square mod q and Euler's criterion gives
2^p = 2^((q - 1)/2) = 1 mod q. Hence q divides 2^p - 1, and 2^p - 1 > q since p >= 5,
so 2^p - 1 is not prime (Euler's classical argument). What is left is 2p + 1 composite,
split into p = 1 mod 3 (H1, where 3 divides 2p + 1) and p = 2 mod 3 (H2).
-/

namespace OMA.R_oeis_a221902_R1

open OMA.S_oeis_a221902

/-- The primes p = f(n) with p = 1 mod 3, so that 3 divides 2p + 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n ≠ 31 → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

/-- The primes p = f(n) with p = 2 mod 3 and 2p + 1 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n ≠ 31 → f n % 3 = 2 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

lemma two_pow_gt {p : ℕ} (h5 : 5 ≤ p) : 2 * p + 2 < 2 ^ p := by
  induction p, h5 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega

lemma euler_mersenne {p : ℕ} (h4 : p % 4 = 3) (hq : (2 * p + 1).Prime) (h5 : 5 ≤ p) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  haveI := Fact.mk hq
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff (show 2 * p + 1 ≠ 2 by omega)).2 (Or.inr (by omega))
  have h20 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpow := (ZMod.euler_criterion (2 * p + 1) h20).1 hsq
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
  have hdvd : 2 * p + 1 ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have := two_pow_gt h5
    omega

lemma f_mod_four (n : ℕ) : f n % 4 = 3 := by
  have hA : (n ^ 2 + n) % 2 = 0 := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_iff.1 (Nat.even_mul_succ_self n)
  unfold f
  omega
end OMA.R_oeis_a221902_R1
end
-- STEP oeis-a221902.R1.H2
example : OMA.R_oeis_a221902_R1.H2 := by
  unfold OMA.R_oeis_a221902_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a221902.R1.H2
-- END oeis-a221902.R1

-- ANC S oeis-a221903
section

/-!
# A221903: Primes of the form 2*n^2 + 42*n + 19.

Source: https://oeis.org/A221903
Credit: @cjchaffin

Conjecture (stated on the OEIS page): `2^a(n) - 1` is not prime; in other words, these primes are included in A054723.

Conventions:
- The terms `a(n)` are the primes `2*n^2 + 42*n + 19` with `n ≥ 1`: the OEIS Mathematica and
  Magma programs both let `n` run from 1, and the data starts at a value for a positive `n`.
  The value at `n = 0` is the prime `19`, which is not a term (and `2^19 - 1` is prime).
-/

namespace OMA.S_oeis_a221903

/-- The quadratic `2*n^2 + 42*n + 19`. -/
def f (n : ℕ) : ℕ := 2 * n ^ 2 + 42 * n + 19

theorem main : ∀ n : ℕ, 1 ≤ n → (f n).Prime → ¬ (2 ^ f n - 1).Prime := by
  sorry

end OMA.S_oeis_a221903


end

-- BEGIN oeis-a221903.R1
section

-- Reduction oeis-a221903.R1 of A221903: for the primes p = 2n^2 + 42n + 19, 2^p - 1 is not prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A221903 to the primes p with 2p + 1 composite
Credit: @loopstudioapp

Every p = f(n) = 2n^2 + 42n + 19 is 3 mod 4, since n(n + 1) is even. If q = 2p + 1 is
prime then q = 7 mod 8, so 2 is a square mod q and Euler's criterion gives
2^p = 2^((q - 1)/2) = 1 mod q. Hence q divides 2^p - 1, and 2^p - 1 > q since p >= 5,
so 2^p - 1 is not prime (Euler's classical argument). What is left is 2p + 1 composite,
split into p = 1 mod 3 (H1, where 3 divides 2p + 1) and p = 2 mod 3 (H2).
-/

namespace OMA.R_oeis_a221903_R1

open OMA.S_oeis_a221903

/-- The primes p = f(n) with p = 1 mod 3, so that 3 divides 2p + 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

/-- The primes p = f(n) with p = 2 mod 3 and 2p + 1 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

lemma two_pow_gt {p : ℕ} (h5 : 5 ≤ p) : 2 * p + 2 < 2 ^ p := by
  induction p, h5 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega

lemma euler_mersenne {p : ℕ} (h4 : p % 4 = 3) (hq : (2 * p + 1).Prime) (h5 : 5 ≤ p) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  haveI := Fact.mk hq
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff (show 2 * p + 1 ≠ 2 by omega)).2 (Or.inr (by omega))
  have h20 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpow := (ZMod.euler_criterion (2 * p + 1) h20).1 hsq
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
  have hdvd : 2 * p + 1 ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have := two_pow_gt h5
    omega

lemma f_mod_four (n : ℕ) : f n % 4 = 3 := by
  have hA : (n ^ 2 + n) % 2 = 0 := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_iff.1 (Nat.even_mul_succ_self n)
  unfold f
  omega
end OMA.R_oeis_a221903_R1
end
-- STEP oeis-a221903.R1.H2
example : OMA.R_oeis_a221903_R1.H2 := by
  unfold OMA.R_oeis_a221903_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a221903.R1.H2
-- END oeis-a221903.R1

-- ANC S oeis-a223732
section

/-!
# A223732: Positive numbers that are the sum of three nonzero squares with no common factor > 1 in exactly one way.

Source: https://oeis.org/A223732
Credit: @EtienneLefranc

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a223732

/-- Ways to write `n` as a sum of three nonzero squares with no common factor > 1,
counted as unordered triples `x ≤ y ≤ z`. -/
def reps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1}

/-- `n` is a term of A223732: a positive number that is the sum of three nonzero squares
with no common factor > 1 in exactly one way. -/
def IsTerm (n : ℕ) : Prop := 0 < n ∧ (reps n).encard = 1

/-- Conjecture (Alois P. Heinz): 793 = 6^2 + 9^2 + 26^2 is the largest element of this sequence. -/

theorem main : IsTerm 793 ∧ ∀ n : ℕ, IsTerm n → n ≤ 793 := by
  sorry

end OMA.S_oeis_a223732



end

-- BEGIN oeis-a223732.R1
section

-- Reduction oeis-a223732.R1 of A223732: sums of three nonzero coprime squares in exactly one way
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a223732: a kernel-checkable range above the conjectured largest term, and the open rest

* `H1`: `793` is a term and no `n` with `793 < n ≤ 3000` is one. Finite, proved in the Lean kernel.
* `H2`: no `n > 3000` is a term. This is the open part of the conjecture.
-/

namespace OMA.R_oeis_a223732_R1

open OMA.S_oeis_a223732

/-- Kernel-checkable: `793` is a term, and no `n` with `793 < n ≤ 3000` is. -/
def H1 : Prop :=
  IsTerm 793 ∧ ∀ n : ℕ, 793 < n → n ≤ 3000 → ¬ IsTerm n

/-- The open part: no term above `3000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → ¬ IsTerm n
end OMA.R_oeis_a223732_R1
end
-- STEP oeis-a223732.R1.H1
example : OMA.R_oeis_a223732_R1.H1 := by
  unfold OMA.R_oeis_a223732_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a223732.R1.H1
-- END oeis-a223732.R1

-- ANC S oeis-a223733
section

/-!
# A223733: Positive numbers that are the sum of three nonzero squares with no common factor > 1 in exactly two ways.

Source: https://oeis.org/A223733
Credit: @EtienneLefranc

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a223733

/-- Ways to write `n` as a sum of three nonzero squares with no common factor > 1,
counted as unordered triples `x ≤ y ≤ z`. -/
def reps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1}

/-- `n` is a term of A223733: a positive number that is the sum of three nonzero squares
with no common factor > 1 in exactly two ways. -/
def IsTerm (n : ℕ) : Prop := 0 < n ∧ (reps n).encard = 2

/-- Conjecture (Alois P. Heinz): a(147) = 1885 = 16^2 + 27^2 + 30^2 = 12^2 + 29^2 + 30^2 is the largest element
of this sequence. Here `a(147) = 1885` means `1885` is a term and exactly 147 terms are `≤ 1885`. -/

theorem main :
    IsTerm 1885 ∧ {n : ℕ | n ≤ 1885 ∧ IsTerm n}.ncard = 147 ∧
      ∀ n : ℕ, IsTerm n → n ≤ 1885 := by
  sorry

end OMA.S_oeis_a223733



end

-- BEGIN oeis-a223733.R1
section

-- Reduction oeis-a223733.R1 of A223733: sums of three nonzero coprime squares in exactly two ways
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a223733: a kernel-checkable range above the conjectured largest term, and the open rest

* `H1`: `1885` is a term and no `n` with `1885 < n ≤ 4000` is one. Finite, proved in the Lean kernel.
* `H2`: exactly 147 terms are `≤ 1885`. Finite (a longer kernel computation).
* `H3`: no `n > 4000` is a term. This is the open part of the conjecture.
-/

namespace OMA.R_oeis_a223733_R1

open OMA.S_oeis_a223733

/-- Kernel-checkable: `1885` is a term, and no `n` with `1885 < n ≤ 4000` is. -/
def H1 : Prop :=
  IsTerm 1885 ∧ ∀ n : ℕ, 1885 < n → n ≤ 4000 → ¬ IsTerm n

/-- Finite: exactly 147 terms are `≤ 1885`. -/
def H2 : Prop :=
  {n : ℕ | n ≤ 1885 ∧ IsTerm n}.ncard = 147

/-- The open part: no term above `4000`. -/
def H3 : Prop :=
  ∀ n : ℕ, 4000 < n → ¬ IsTerm n
end OMA.R_oeis_a223733_R1
end
-- STEP oeis-a223733.R1.H1
example : OMA.R_oeis_a223733_R1.H1 := by
  unfold OMA.R_oeis_a223733_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a223733.R1.H1
-- STEP oeis-a223733.R1.H2
example : OMA.R_oeis_a223733_R1.H2 := by
  unfold OMA.R_oeis_a223733_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a223733.R1.H2
-- END oeis-a223733.R1

-- ANC S oeis-a223734
section

/-!
# A223734: Positive numbers that are the sum of three nonzero squares with no common factor > 1 in exactly three ways.

Source: https://oeis.org/A223734
Credit: @EtienneLefranc

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a223734

/-- Ways to write `n` as a sum of three nonzero squares with no common factor > 1,
counted as unordered triples `x ≤ y ≤ z`. -/
def reps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1}

/-- `n` is a term of A223734: a positive number that is the sum of three nonzero squares
with no common factor > 1 in exactly three ways. -/
def IsTerm (n : ℕ) : Prop := 0 < n ∧ (reps n).encard = 3

/-- Conjecture (Alois P. Heinz): a(185) = 4075 = 31^2 + 33^2 + 45^2 = 23^2 + 39^2 + 45^2 = 5^2 + 9^2 + 63^2 is the largest element
of this sequence. Here `a(185) = 4075` means `4075` is a term and exactly 185 terms are `≤ 4075`. -/

theorem main :
    IsTerm 4075 ∧ {n : ℕ | n ≤ 4075 ∧ IsTerm n}.ncard = 185 ∧
      ∀ n : ℕ, IsTerm n → n ≤ 4075 := by
  sorry

end OMA.S_oeis_a223734



end

-- BEGIN oeis-a223734.R1
section

-- Reduction oeis-a223734.R1 of A223734: sums of three nonzero coprime squares in exactly three ways
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a223734: a kernel-checkable range above the conjectured largest term, and the open rest

* `H1`: `4075` is a term and no `n` with `4075 < n ≤ 6000` is one. Finite, proved in the Lean kernel.
* `H2`: exactly 185 terms are `≤ 4075`. Finite (a longer kernel computation).
* `H3`: no `n > 6000` is a term. This is the open part of the conjecture.
-/

namespace OMA.R_oeis_a223734_R1

open OMA.S_oeis_a223734

/-- Kernel-checkable: `4075` is a term, and no `n` with `4075 < n ≤ 6000` is. -/
def H1 : Prop :=
  IsTerm 4075 ∧ ∀ n : ℕ, 4075 < n → n ≤ 6000 → ¬ IsTerm n

/-- Finite: exactly 185 terms are `≤ 4075`. -/
def H2 : Prop :=
  {n : ℕ | n ≤ 4075 ∧ IsTerm n}.ncard = 185

/-- The open part: no term above `6000`. -/
def H3 : Prop :=
  ∀ n : ℕ, 6000 < n → ¬ IsTerm n
end OMA.R_oeis_a223734_R1
end
-- STEP oeis-a223734.R1.H1
example : OMA.R_oeis_a223734_R1.H1 := by
  unfold OMA.R_oeis_a223734_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a223734.R1.H1
-- STEP oeis-a223734.R1.H2
example : OMA.R_oeis_a223734_R1.H2 := by
  unfold OMA.R_oeis_a223734_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a223734.R1.H2
-- END oeis-a223734.R1

-- ANC S oeis-a224274
section

/-!
# A224274: a(n) = binomial(4*n,n)/4

Source: https://oeis.org/A224274
Credit: @niclorusso

Conjecture (in the comments of A224274): a(n) == 1 (mod n^3) iff n is an odd prime.

Conventions:
* The sequence has offset 1: a(n) = binomial(4n, n) / 4 for n >= 1. The division is exact, since
  binomial(4n, n) = 4 * binomial(4n - 1, n - 1).
* The congruence is `Nat.ModEq (n ^ 3) (a n) 1`.
* n ranges over n >= 2. For n = 1 every integer is congruent to 1 modulo 1^3 = 1, so the
  equivalence would fail for the trivial reason that 1 is not prime; the conjecture is about the
  moduli n^3 with n > 1.
-/

namespace OMA.S_oeis_a224274

/-- A224274: `a n = binomial(4n, n) / 4` (an exact division for `n >= 1`). -/
def a (n : ℕ) : ℕ := (4 * n).choose n / 4

/-- The conjecture on A224274: for `n >= 2`, `a(n) == 1 (mod n^3)` if and only if `n` is an odd
prime. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ((a n ≡ 1 [MOD n ^ 3]) ↔ (n.Prime ∧ Odd n)) := by
  sorry

end OMA.S_oeis_a224274


end

-- BEGIN oeis-a224274.R1
section

/-! The conjecture recorded at OEIS A224274 is an equivalence: for `n ≥ 2`,
`a(n) = binomial(4n, n) / 4 ≡ 1 (mod n^3)` if and only if `n` is an odd prime.

The forward direction (every odd prime satisfies the congruence) is classical: since
`binomial(4p, p) = 4 * binomial(4p - 1, p - 1)`, it says `binomial(4p - 1, p - 1) ≡ 1 (mod p^3)`,
a case of the theorems of Wolstenholme, Ljunggren and Jacobsthal on `binomial(ap, bp)`
modulo `p^3` for `p ≥ 5`; for `p = 3` it is the computation `a(3) = 55 ≡ 1 (mod 27)`.
It is `H1`.

The backward direction (the congruence forces `n` to be an odd prime), a converse of
Wolstenholme type, is the open part of the conjecture. It is `H2`. -/

namespace OMA.R_oeis_a224274_R1

/-- The classical direction: every odd prime `p` satisfies `a(p) ≡ 1 (mod p^3)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → OMA.S_oeis_a224274.a p ≡ 1 [MOD p ^ 3]

/-- The open direction: for `n ≥ 2`, `a(n) ≡ 1 (mod n^3)` forces `n` to be an odd prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → OMA.S_oeis_a224274.a n ≡ 1 [MOD n ^ 3] → n.Prime ∧ Odd n
end OMA.R_oeis_a224274_R1
end
-- STEP oeis-a224274.R1.H1
example : OMA.R_oeis_a224274_R1.H1 := by
  unfold OMA.R_oeis_a224274_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a224274.R1.H1
-- END oeis-a224274.R1

-- ANC S oeis-a224487
section

/-!
# A224487: Least integer b > F(n) such that sum_{k=1}^n F(k)*b^{k-1} is prime, where F = A000045.

Source: https://oeis.org/A224487
Credit: @prasledi

Conjecture (Zhi-Wei Sun, in the COMMENTS of A224487): for any n > 1 we have a(n) < F(n+4);
moreover, there are infinitely many integers b > F(n) such that sum_{k=1}^n F(k)*b^{k-1} is
prime.

Formalization notes:
* F is Mathlib's `Nat.fib` (F(0) = 0, F(1) = F(2) = 1), which is A000045.
* `S n b = sum_{k=1}^n F(k) * b^(k-1)`, with b a natural number (b > F(n) >= 1).
* a(n) is the least b > F(n) with S n b prime, so a(n) < F(n+4) says exactly that some b with
  F(n) < b < F(n+4) makes S n b prime. This is stated directly, without the minimum.
* The second part is stated for every n > 1 as well: the set of b > F(n) with S n b prime is
  infinite.
* The definition reproduces the OEIS data a(2..15) = 2, 4, 4, 6, 10, 39, 102, 44, 165, 96, 154,
  446, 406, 714, and a(n) < F(n+4) holds there.
-/

namespace OMA.S_oeis_a224487

/-- `S n b = ∑_{k=1}^n F(k) * b^(k-1)`. -/
def S (n b : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, Nat.fib k * b ^ (k - 1)

/-- Sun's conjecture on A224487 (both parts). -/
theorem main :
    (∀ n : ℕ, 1 < n → ∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime) ∧
      (∀ n : ℕ, 1 < n → {b : ℕ | Nat.fib n < b ∧ (S n b).Prime}.Infinite) := by
  sorry

end OMA.S_oeis_a224487


end

-- BEGIN oeis-a224487.R1
section

-- Reduction oeis-a224487.R1 of A224487: least b > F(n) with sum_{k=1}^n F(k)*b^(k-1) prime
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a224487: a kernel-checkable initial range, and the open rest

* `H1`: part 1 of the conjecture for `n ≤ 6`. Finite, proved in the Lean kernel by checked witnesses.
* `H2`: part 1 for every `n > 7`. Open.
* `H3`: part 2 (infinitely many prime values for each `n > 1`). Open.
-/

namespace OMA.R_oeis_a224487_R1

open OMA.S_oeis_a224487

/-- The finite range of part 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 6 → ∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime

/-- The open rest of part 1. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → ∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime

/-- Part 2, unchanged. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → {b : ℕ | Nat.fib n < b ∧ (S n b).Prime}.Infinite
end OMA.R_oeis_a224487_R1
end
-- STEP oeis-a224487.R1.H1
example : OMA.R_oeis_a224487_R1.H1 := by
  unfold OMA.R_oeis_a224487_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a224487.R1.H1
-- END oeis-a224487.R1

-- ANC S oeis-a227864
section

/-!
# A227864: Smallest base in which n's digital reversal is prime, or 0 if no such base exists

Source: https://oeis.org/A227864
Credit: @niclorusso

Conjecture 1 (in the comments of A227864): 0, 1 and 4 are the only values where there is no base
in which a digital reversal makes a prime.

Conventions:
* Bases are integers b >= 2. The digital reversal of n in base b reverses the base-b digits of n:
  `Nat.ofDigits b (Nat.digits b n).reverse` (`Nat.digits b n` lists the base-b digits of n, least
  significant first, with no leading zeros; leading zeros created by the reversal are dropped).
* n ranges over the natural numbers (offset 0); a(n) = 0 exactly when no base works.
* "the only values" is stated as a set equality.
-/

namespace OMA.S_oeis_a227864

/-- The digital reversal of `n` in base `b`. -/
def reversal (b n : ℕ) : ℕ := Nat.ofDigits b (Nat.digits b n).reverse

/-- Conjecture 1 on A227864: the `n` whose digital reversal is prime in no base `b >= 2` are
exactly `0`, `1` and `4`. -/
theorem main : {n : ℕ | ¬ ∃ b : ℕ, 2 ≤ b ∧ (reversal b n).Prime} = {0, 1, 4} := by
  sorry

end OMA.S_oeis_a227864


end

-- BEGIN oeis-a227864.R1
section

-- Credit: @physbuzz
namespace OMA.R_oeis_a227864_R1
open OMA.S_oeis_a227864

lemma reversed_factor (b p : ℕ) (hp : p.Prime) (small : p < b) : reversal b (b*p) = p := by
  rw [reversal,Nat.digits_base_mul (hp.one_lt.trans small) hp.pos,Nat.digits_of_lt b p hp.ne_zero small]
  simp [Nat.ofDigits_cons]

theorem only_prime_square (n : ℕ) (hn : 2 ≤ n)
    (bad : ¬ ∃ b : ℕ, 2 ≤ b ∧ (reversal b n).Prime) : ∃ p : ℕ, p.Prime ∧ n = p^2 := by
  by_cases prime : n.Prime
  · apply False.elim
    apply bad
    refine ⟨n+1,by omega,?_⟩
    simpa [reversal,Nat.digits_of_lt (n+1) n prime.ne_zero (by omega)] using prime
  · let p := n.minFac
    let b := n/p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have mult : b*p = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
    have cmp : p ≤ b := Nat.minFac_le_div (by omega) prime
    obtain lt|eq := lt_or_eq_of_le cmp
    · exact False.elim (bad ⟨b, hp.two_le.trans cmp,by rwa [← mult,reversed_factor b p hp lt]⟩)
    · exact ⟨p,hp,by rw [← mult,← eq,pow_two]⟩

lemma four_bad : ¬ ∃ b : ℕ, 2 ≤ b ∧ (reversal b 4).Prime := by
  rintro ⟨b,hb,h⟩
  by_cases big : 4 < b
  · exact (by decide : ¬Nat.Prime 4) (by simpa [reversal,Nat.digits_of_lt b 4 (by decide) big] using h)
  · interval_cases b <;> revert h <;> decide +kernel


/-- In a base between p and p² the square has exactly two digits. -/
lemma two_digit_reversal (p b : ℕ) (hp : 2 ≤ p) (lo : p < b) (hi : b ≤ p^2) :
    reversal b (p^2) = (p^2 % b)*b + p^2/b := by
  have pos : 0 < p^2/b := Nat.div_pos hi (by omega)
  have low : p^2/b < b := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
  have step := Nat.digits_def' (by omega : 1 < b) (by positivity : 0 < p^2)
  rw [reversal,step,Nat.digits_of_lt b _ (by omega) low]
  simp [Nat.ofDigits_cons,Nat.mul_comm,Nat.add_comm]

/-- A base larger than the square leaves a single composite digit. -/
lemma above_square (p b : ℕ) (hp : 2 ≤ p) (h : p^2 < b) :
    ¬(reversal b (p^2)).Prime := by
  simpa [reversal,Nat.digits_of_lt b (p^2) (by positivity) h]
    using (Nat.Prime.not_prime_pow (x := p) (by decide : 2 ≤ 2))

/-- The finite part asks for base certificates for the odd prime roots up to 2000. -/
def H1 : Prop := ∀ p : ℕ, 3 ≤ p → p ≤ 2000 → p.Prime →
    ∃ b : ℕ, 2 ≤ b ∧ (reversal b (p^2)).Prime

/-- If every two-digit candidate is composite, a large prime square has a witness
among the bases at most its root. Both base ranges are explicit and finite for each p. -/
def H2 : Prop := ∀ p : ℕ, 2000 < p → p.Prime →
    (∀ b : ℕ, p < b → b ≤ p^2 → ¬((p^2%b)*b + p^2/b).Prime) →
    ∃ b : ℕ, 2 ≤ b ∧ b ≤ p ∧ (reversal b (p^2)).Prime
end OMA.R_oeis_a227864_R1
end
-- STEP oeis-a227864.R1.H1
example : OMA.R_oeis_a227864_R1.H1 := by
  unfold OMA.R_oeis_a227864_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a227864.R1.H1
-- END oeis-a227864.R1

-- ANC S oeis-a228456
section

/-!
# OEIS A228456: Hankel determinants of A086618

Source: https://oeis.org/A228456
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the determinant of the `(n+1) × (n+1)` matrix with `(i, j)` entry `b(i + j)`,
`0 ≤ i, j ≤ n`, where `b = A086618`, `b(m) = ∑_{k=0}^{m} C(m, k)² C_k` (`C_k` Catalan).
Conjectures (Sun, OEIS entry): (i) `a(n)` is always positive and odd, and not `≡ 7 (mod 8)`;
(ii) `a(n)^(1/n²) → 9/4`.

Conventions:
* `n ≥ 0` in (i), and the limit in (ii) is over `n → ∞` (`n ≥ 1`).
-/

namespace OMA.S_oeis_a228456

open Filter Topology

/-- A086618. -/
def b (m : ℕ) : ℤ := ∑ k ∈ Finset.range (m + 1), ((m.choose k) ^ 2 * catalan k : ℕ)

/-- The Hankel determinant `a(n)`. -/
def a (n : ℕ) : ℤ := (Matrix.of fun i j : Fin (n + 1) => b (i + j)).det

/-- Conjectures (i) and (ii). -/
theorem main :
    (∀ n : ℕ, 0 < a n ∧ Odd (a n) ∧ a n % 8 ≠ 7) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 (9 / 4)) := by
  sorry

end OMA.S_oeis_a228456


end

-- BEGIN oeis-a228456.R1
section

/-!
# Beach's bounds and the last residue class of A228456

Christopher Beach's preprint proves the two-sided determinant estimate H1 and
the congruence law modulo four. H2 isolates only the part of that congruence
law needed here. H3 is the residual class, where the determinant must be three
modulo eight. We derive the normalized limit by a squeeze between two
vanishing-exponent powers, including the positivity needed for real powers.

Reference: C. Beach, https://doi.org/10.5281/zenodo.24438853.
-/
namespace OMA.R_oeis_a228456_R1

open Filter Topology
open OMA.S_oeis_a228456

/-- Beach's two-sided estimate for the determinant. -/
def H1 : Prop := ∀ n : ℕ,
  (9 / 4 : ℝ) ^ (n ^ 2) / 4 ^ n ≤ (a n : ℝ) ∧
  (a n : ℝ) ≤ 9 ^ n * (9 / 4 : ℝ) ^ (n ^ 2)

/-- The three index classes already determined sufficiently modulo four. -/
def H2 : Prop := ∀ n : ℕ, n % 4 ≠ 1 → a n % 4 = 1

/-- The remaining index class modulo four, now at the required precision. -/
def H3 : Prop := ∀ m : ℕ, a (4 * m + 1) % 8 = 3

lemma root_linear (c : ℝ) (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    (c ^ n) ^ ((1 : ℝ) / (n : ℝ)^2) = c ^ ((1 : ℝ) / n) := by
  rw [← Real.rpow_natCast_mul hc]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma root_quadratic (c : ℝ) (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    (c ^ (n^2)) ^ ((1 : ℝ) / (n : ℝ)^2) = c := by
  rw [one_div, ← Nat.cast_pow]
  exact Real.pow_rpow_inv_natCast hc (pow_ne_zero _ hn.ne')

lemma root_const_limit (c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun n : ℕ => c ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
  have h := (Real.continuousAt_const_rpow (b := (0:ℝ)) hc).tendsto.comp
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [Function.comp_def] using h

lemma growth_of_bounds (h1 : H1) :
    Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ)^2))
      atTop (𝓝 (9 / 4)) := by
  have lo : Tendsto (fun n : ℕ => (9 / 4 : ℝ) / 4 ^ ((1 : ℝ) / n))
      atTop (𝓝 (9 / 4)) := by
    have h := (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (9 / 4 : ℝ))).div
      (root_const_limit 4 (by norm_num)) (by norm_num)
    change Tendsto (fun n : ℕ => (9 / 4 : ℝ) / (4 : ℝ) ^ ((1 : ℝ) / n)) atTop
      (𝓝 ((9 / 4 : ℝ) / 1)) at h
    simpa only [div_one] using h
  have hi : Tendsto (fun n : ℕ => (9:ℝ) ^ ((1 : ℝ) / n) * (9 / 4 : ℝ))
      atTop (𝓝 (9 / 4)) := by
    simpa using (root_const_limit 9 (by norm_num)).mul_const (9 / 4 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := Real.rpow_le_rpow (by positivity) (h1 n).1
      (by positivity : 0 ≤ (1:ℝ) / (n:ℝ)^2)
    rwa [Real.div_rpow (by positivity) (by positivity), root_quadratic _ (by norm_num) hn,
      root_linear _ (by norm_num) hn] at h
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have ha : 0 ≤ (a n : ℝ) := le_trans (by positivity) (h1 n).1
    have h := Real.rpow_le_rpow ha (h1 n).2
      (by positivity : 0 ≤ (1:ℝ) / (n:ℝ)^2)
    rwa [Real.mul_rpow (by positivity) (by positivity), root_linear _ (by norm_num) hn,
      root_quadratic _ (by norm_num) hn] at h
end OMA.R_oeis_a228456_R1
end
-- STEP oeis-a228456.R1.H2
example : OMA.R_oeis_a228456_R1.H2 := by
  unfold OMA.R_oeis_a228456_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a228456.R1.H2
-- STEP oeis-a228456.R1.H3
example : OMA.R_oeis_a228456_R1.H3 := by
  unfold OMA.R_oeis_a228456_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a228456.R1.H3
-- END oeis-a228456.R1

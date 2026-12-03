import Mathlib
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
set_option maxHeartbeats 40000

-- ANC S oeis-a025064
section

/-!
# Positions of representable numbers of the form 3k² (OEIS A025064)

A025060 lists the positive values of ab + bc + ac for 0 < a < b < c, in increasing
order without repetition. A025064 gives the positions of the values of the form
3k² in that list. Both ranks start at one. Robert Israel's formula starts at
index 22 of A025064.

Source: https://oeis.org/A025064 (OEIS Foundation, CC BY-SA 4.0)
Formalization: @DomTheDeveloper
-/

namespace OMA.S_oeis_a025064

def Representable (m : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ m = a * b + b * c + a * c

noncomputable def countTo (P : ℕ → Prop) (m : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 m).filter P).card

theorem main : ∀ n : ℕ, 22 ≤ n → ∃ k : ℕ, 0 < k ∧ Representable (3 * k ^ 2) ∧
    countTo (fun j => Representable (3 * j ^ 2)) k = n ∧
    countTo Representable (3 * k ^ 2) = 3 * n ^ 2 + 18 * n - 38 := by
  sorry

end OMA.S_oeis_a025064


end

-- ANC R oeis-a025064.R1
section

/-!
The rank calculation reduces to representability above 1848. The class 3 mod 4
has an explicit witness. The initial counts are verified by bounded search
inside Lean. The two remaining tails correspond to the complementary residue
classes 1 mod 4 and 0 or 2 mod 4.

Credit: @caa1982.
-/

namespace OMA.R_oeis_a025064_R1

open OMA.S_oeis_a025064 Finset

/-- The odd tail in the residue class 1 modulo 4. -/
def H1 : Prop := ∀ m : ℕ, 1848 < m → m % 4 = 1 → Representable m

/-- The even tail. -/
def H2 : Prop := ∀ m : ℕ, 1848 < m → m % 2 = 0 → Representable m

lemma rep_three {m : ℕ} (hm : 1848 < m) (h : m % 4 = 3) :
    Representable m := by
  refine ⟨1, 3, m / 4, by decide, by decide, by omega, ?_⟩
  omega

private lemma rep_tail (h₁ : H1) (h₂ : H2) {m : ℕ} (hm : 1848 < m) :
    Representable m := by
  by_cases even : m % 2 = 0
  · exact h₂ m hm even
  · by_cases one : m % 4 = 1
    · exact h₁ m hm one
    · exact rep_three hm (by omega)

-- If a < b < c is a witness, then b² ≤ m and c is determined by a and b.
private def candidate (m a b : ℕ) : Bool :=
  let c := (m - a * b) / (a + b)
  decide (0 < a ∧ a < b ∧ b < c ∧ m = a * b + b * c + a * c)

private def repTest (m : ℕ) : Bool :=
  (List.range (m.sqrt + 1)).any fun a =>
    (List.range (m.sqrt + 1)).any fun b => candidate m a b

private lemma repTest_correct (m : ℕ) : repTest m = true ↔ Representable m := by
  simp only [repTest, List.any_eq_true, List.mem_range, candidate, decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, b, _, ha, hab, hbc, hm⟩
    exact ⟨a, b, (m - a * b) / (a + b), ha, hab, hbc, hm⟩
  · rintro ⟨a, b, c, ha, hab, hbc, hm⟩
    have hb : b ≤ m.sqrt := Nat.le_sqrt.mpr (calc
      b * b ≤ b * c := Nat.mul_le_mul_left b hbc.le
      _ ≤ m := by omega)
    have hc : (m - a * b) / (a + b) = c := by
      have he : m = a * b + (a + b) * c := by rw [hm]; ring
      rw [he, Nat.add_sub_cancel_left]
      exact Nat.mul_div_cancel_left c (by omega)
    exact ⟨a, by omega, b, by omega, ha, hab, by simpa only [hc] using hbc,
      by simpa only [hc] using hm⟩

private def missing (f : ℕ → Bool) (m : ℕ) : ℕ :=
  ((Icc 1 m).filter fun j => f j = false).card

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma missing_small : missing repTest 1848 = 65 := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma missing_squares : missing (fun j => repTest (3 * j ^ 2)) 24 = 3 := by
  decide +kernel

private lemma rank_tail (P : ℕ → Prop) (f : ℕ → Bool)
    (hf : ∀ j, f j = true ↔ P j) {b m : ℕ} (hbm : b ≤ m)
    (htail : ∀ j, b < j → P j) :
    countTo P m = m - missing f b := by
  classical
  have hfilter : ((Icc 1 m).filter fun j => ¬ P j) =
      (Icc 1 b).filter fun j => f j = false := by
    ext j
    simp only [mem_filter, mem_Icc, ← hf, Bool.not_eq_true]
    constructor
    · rintro ⟨⟨hj, _⟩, hfalse⟩
      refine ⟨⟨hj, le_of_not_gt ?_⟩, hfalse⟩
      intro h
      rw [(hf j).mpr (htail j h)] at hfalse
      contradiction
    · rintro ⟨⟨hj, hjb⟩, hfalse⟩
      exact ⟨⟨hj, hjb.trans hbm⟩, hfalse⟩
  have hcount := card_filter_add_card_filter_not (s := Icc 1 m) P
  rw [hfilter, Nat.card_Icc] at hcount
  change countTo P m + missing f b = m + 1 - 1 at hcount
  omega
end OMA.R_oeis_a025064_R1
end

-- BEGIN oeis-a025064.R1.H2.R1
section

namespace OMA.R_oeis_a025064_R1_H2_R1

open OMA.S_oeis_a025064

-- Liang, On the Diophantine equation ab + bc + ca = N and Euler's idoneal numbers,
-- Proposition 2 and the even part of Proposition 3.
def H1 : Prop :=
  ∀ n : ℕ, 462 < n → n % 4 = 2 → Squarefree n → Representable n

def H2 : Prop :=
  ∀ n : ℕ, 1848 < n → n % 2 = 0 → ¬ Representable n →
    (n % 4 = 2 ∧ Squarefree n) ∨
      ∃ q : ℕ, n = 4 * q ∧ q % 4 = 2 ∧ Squarefree q
end OMA.R_oeis_a025064_R1_H2_R1
end
-- STEP oeis-a025064.R1.H2.R1.H2
example : OMA.R_oeis_a025064_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a025064_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a025064.R1.H2.R1.H2
-- END oeis-a025064.R1.H2.R1

-- ANC S oeis-a026125
section

/-!
# A recurrence for OEIS A026125

Source: https://oeis.org/A026125
Credit: @hermitokatt

The sequence (offset 3): a(n) is the number of sequences `(s(0), …, s(n))` of nonnegative integers with `s(0) = 1`, `s(n) = 4`, `|s(1) - s(0)| = 1`, and `|s(i) - s(i-1)| ≤ 1` for `i ≥ 2`.
Data: 1, 3, 11, 35, 110, 336, ….

The conjecture (R. J. Mathar, Jun 23 2013):
`-(n+7)(n-3) a(n) + (4n+17)(n-3) a(n-1) + (-2n^2+13n+27) a(n-2) - (4n+5)(n-3) a(n-3) + 3(n-3)(n-4) a(n-4) = 0`.

Reading.
* Each recurrence is stated for every `n` for which all its terms are defined: `n ≥ 7` (the offset is 3);
  checked numerically against a direct count for `n ≤ 39`, and the count reproduces the
  listed data.
* A sequence `(s(0), …, s(n))` is a function `Fin (n + 1) → ℕ`; the set of admissible ones is
  finite (each `s(i)` is within distance `i` of `s(0)`), so `Set.ncard` is its number of elements.
* Terms and coefficients are in `ℤ`.
-/

namespace OMA.S_oeis_a026125

/-- The admissible sequences `(s(0), …, s(n))`. -/
def walks (n : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {s | (∀ i : Fin (n + 1), i.val = 0 → s i = 1) ∧
       (∀ i : Fin (n + 1), i.val = n → s i = 4) ∧
       (∀ i j : Fin (n + 1), j.val = i.val + 1 → j.val ≤ 1 → |(s j : ℤ) - (s i : ℤ)| = 1) ∧
       (∀ i j : Fin (n + 1), j.val = i.val + 1 → 1 < j.val → |(s j : ℤ) - (s i : ℤ)| ≤ 1)}

/-- A026125: the number of admissible sequences. -/
noncomputable def a (n : ℕ) : ℤ := ((walks n).ncard : ℤ)

/-- Mathar's conjectured recurrence, for all `n ≥ 7`. -/
theorem main : ∀ n : ℕ, 7 ≤ n →
    -((n : ℤ) + 7) * ((n : ℤ) - 3) * a n + (4 * (n : ℤ) + 17) * ((n : ℤ) - 3) * a (n - 1) +
      (-2 * (n : ℤ) ^ 2 + 13 * (n : ℤ) + 27) * a (n - 2) - (4 * (n : ℤ) + 5) * ((n : ℤ) - 3) * a (n - 3) +
      3 * ((n : ℤ) - 3) * ((n : ℤ) - 4) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a026125


end

-- BEGIN oeis-a026125.R1
section

-- Reduction of OEIS A026125.
-- Credit: @m-miyawaki-m

namespace OMA.R_oeis_a026125_R1

open PowerSeries

private theorem coeff_shift (f : PowerSeries ℤ) {n k : ℕ} (h : k ≤ n) :
    coeff n (X ^ k * f) = coeff (n - k) f := by
  rw [coeff_X_pow_mul']
  simp [h]

private theorem coeff_shift_one (f : PowerSeries ℤ) {n : ℕ} (h : 1 ≤ n) :
    coeff n (X * f) = coeff (n - 1) f := by
  simpa only [pow_one] using coeff_shift f h

/-- Reflection at height -1 gives the generating function for the walks. -/
def H1 : Prop :=
  ∃ r : PowerSeries ℤ, r = X * (1 + r + r ^ 2) ∧
    ∀ n : ℕ, coeff n (r ^ 3 + (2 : ℤ) • r ^ 5 + r ^ 7) = OMA.S_oeis_a026125.a n

/-- The Euler-operator identity follows by differentiating the implicit equation for r. -/
def H2 : Prop :=
  ∀ r : PowerSeries ℤ, r = X * (1 + r + r ^ 2) →
    let f := r ^ 3 + (2 : ℤ) • r ^ 5 + r ^ 7
    let euler (g : PowerSeries ℤ) := PowerSeries.mk fun n => (n : ℤ) * coeff n g
    let d := euler f
    let dd := euler d
    (-dd - (4 : ℤ) • d + (21 : ℤ) • f) +
      X * ((4 : ℤ) • dd + (13 : ℤ) • d - (42 : ℤ) • f) +
      X ^ 2 * ((-2 : ℤ) • dd + (5 : ℤ) • d + (45 : ℤ) • f) +
      X ^ 3 * ((-4 : ℤ) • dd - (17 : ℤ) • d) +
      X ^ 4 * ((3 : ℤ) • dd + (3 : ℤ) • d) = 0
end OMA.R_oeis_a026125_R1
end
-- STEP oeis-a026125.R1.H1
example : OMA.R_oeis_a026125_R1.H1 := by
  unfold OMA.R_oeis_a026125_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a026125.R1.H1
-- STEP oeis-a026125.R1.H2
example : OMA.R_oeis_a026125_R1.H2 := by
  unfold OMA.R_oeis_a026125_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a026125.R1.H2
-- END oeis-a026125.R1

-- ANC S oeis-a027697
section

/-!
# OEIS A027697: odious primes versus evil primes

Source: https://oeis.org/A027697
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Odious primes (A027697) have an odd number of `1`s in binary; evil primes (A027699) an even
number. Conjecture (OEIS entry): `a(n) < A027699(n)` except for `n = 2`, and moreover
`A027699(n) - a(n) → ∞`.

Conventions:
* Offset `1`: `a(n)` is `Nat.nth` (from `0`) at `n - 1` of the odious primes, likewise for the
  evil primes; both sets are infinite (by Drmota–Mauduit–Rivat), so `Nat.nth` enumerates them.
* `n ≥ 1`, `n ≠ 2` in the inequality.
-/

namespace OMA.S_oeis_a027697

open Filter

/-- Binary weight. -/
def s2 (k : ℕ) : ℕ := ((Nat.digits 2 k).filter (· = 1)).length

/-- `n`-th odious prime (offset `1`). -/
noncomputable def odious (n : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ Odd (s2 p)) (n - 1)

/-- `n`-th evil prime (offset `1`). -/
noncomputable def evil (n : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ Even (s2 p)) (n - 1)

/-- `odious n < evil n` for `n ≥ 1`, `n ≠ 2`, and `evil n - odious n → ∞`. -/
theorem main : (∀ n : ℕ, 1 ≤ n → n ≠ 2 → odious n < evil n) ∧
    Tendsto (fun n : ℕ => (evil n : ℤ) - odious n) atTop atTop := by
  sorry

end OMA.S_oeis_a027697


end

-- ANC R oeis-a027697.R1
section

/-! Express the prime race and its growing lead through counting functions. -/

namespace OMA.R_oeis_a027697_R1

open Filter OMA.S_oeis_a027697

/-- Both parity classes contain infinitely many primes. -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ Odd (s2 p)}.Infinite ∧
    {p : ℕ | p.Prime ∧ Even (s2 p)}.Infinite

/-- At each even-parity prime other than the second, strictly more odd-parity
primes precede it than even-parity primes. -/
def H2 : Prop :=
  ∀ x : ℕ, x.Prime ∧ Even (s2 x) →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x ≠ 1 →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x <
      Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

/-- At sufficiently large odd-parity primes, the lead survives any fixed shift
of the cutoff for counting even-parity primes. -/
def H3 : Prop :=
  ∀ B : ℕ, ∀ᶠ x : ℕ in atTop, x.Prime ∧ Odd (s2 x) →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) (x + B) ≤
      Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x
end OMA.R_oeis_a027697_R1
end

-- BEGIN oeis-a027697.R1.H3.R1
section

-- Reduction oeis-a027697.R1.H3.R1 of step oeis-a027697.R1.H3
-- Credit: @arindale

/-!
# The shifted odious-prime race: a growing lead versus a counting bound

`H3` of the parent reduction says that for every fixed shift `B`, eventually at an odious prime
`x` the evil primes up to `x + B` are no more numerous than the odious primes up to `x`.

A window of `B` consecutive integers contains at most `B` primes, so
`evil(x + B) ≤ evil(x) + B`.  Hence the target follows from the statement that the lead of the
odious primes over the evil primes at odious primes is unbounded: for every `B`, eventually
`evil(x) + B ≤ odious(x)`.  That is the genuine content (the Chebyshev-type bias of the two
binary-weight classes), while the window bound is an elementary counting fact.
-/

namespace OMA.R_oeis_a027697_R1_H3_R1

open Filter OMA.S_oeis_a027697

/-- The lead of the odious primes over the evil primes is unbounded along odious primes. -/
def H1 : Prop :=
  ∀ B : ℕ, ∀ᶠ x : ℕ in atTop, x.Prime ∧ Odd (s2 x) →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x + B ≤
      Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

/-- A window of `B` consecutive integers contains at most `B` evil primes. -/
def H2 : Prop :=
  ∀ x B : ℕ,
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) (x + B) ≤
      Nat.count (fun p => p.Prime ∧ Even (s2 p)) x + B
end OMA.R_oeis_a027697_R1_H3_R1
end
-- STEP oeis-a027697.R1.H3.R1.H2
example : OMA.R_oeis_a027697_R1_H3_R1.H2 := by
  unfold OMA.R_oeis_a027697_R1_H3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a027697.R1.H3.R1.H2
-- END oeis-a027697.R1.H3.R1

-- ANC S oeis-a028576
section

/-!
# OEIS A028576: divisibility of (1/(4n)) Sum_{d|n} mu(n/d) binomial(2d,d)^2

Source: https://oeis.org/A028576
Credit: @sntntHb

A028576: `a(n) = (1/(4*n)) * Sum_{d|n} mu(n/d) * binomial(2*d, d)^2` (offset 1).

F. Chapoton (Feb 25 2026) conjectures: `a(n)` is divisible by `n` and `3*a(n)` by `n^2`.

Formalized: `S n` is the integer `Sum_{d|n} mu(n/d) * binomial(2*d, d)^2` and `a n` is `S n`
divided by `4*n` (the sequence is integral, so this division is exact). `main` states that for
every `n >= 1`, `n` divides `a n` and `n^2` divides `3 * a n`.
-/

namespace OMA.S_oeis_a028576

/-- `Sum_{d|n} mu(n/d) * binomial(2*d, d)^2`. -/
def S (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * ((2 * d).choose d : ℤ) ^ 2

/-- `a(n) = S(n) / (4*n)`. -/
def a (n : ℕ) : ℤ := S n / (4 * n)

theorem main : ∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ a n ∧ (n : ℤ) ^ 2 ∣ 3 * a n := by
  sorry

end OMA.S_oeis_a028576


end

-- BEGIN oeis-a028576.R1
section

/-!
The Möbius sum reduces to differences of squared central binomial coefficients
at consecutive powers of each prime. H1 covers odd primes and H2 covers the
extra powers of two needed for division by 4n.

See Straub, Multivariate Apéry numbers and supercongruences of rational
functions, Lemma 5.1.
https://msp.org/ant/2014/8-8/ant-v8-n8-p07-s.pdf
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace OMA.R_oeis_a028576_R1

private theorem reindex_S (n : ℕ) : OMA.S_oeis_a028576.S n =
    ∑ d ∈ n.divisors, μ d * ((2 * (n / d)).choose (n / d) : ℤ) ^ 2 := by
  unfold OMA.S_oeis_a028576.S
  rw [← Nat.sum_divisorsAntidiagonal (fun d e => μ e * ((2 * d).choose d : ℤ) ^ 2),
    Nat.sum_divisorsAntidiagonal' (fun d e => μ e * ((2 * d).choose d : ℤ) ^ 2)]

theorem numerator_prime_power (f : ℕ → ℤ) {p m : ℕ}
    (hp : p.Prime) (hpm : p.Coprime m) (k : ℕ) :
    (∑ d ∈ (p ^ (k + 1) * m).divisors, μ d * f (p ^ (k + 1) * m / d)) =
      ∑ d ∈ m.divisors, μ d * (f (p ^ (k + 1) * (m / d)) - f (p ^ k * (m / d))) := by
  classical
  rw [(hpm.pow_left (k + 1)).divisors_mul, Finset.sum_map]
  change (∑ x ∈ ((p ^ (k + 1)).divisors ×ˢ m.divisors).attach,
    μ (x.val.1 * x.val.2) * f (p ^ (k + 1) * m / (x.val.1 * x.val.2))) = _
  rw [Finset.sum_attach (f := fun x : ℕ × ℕ =>
    μ (x.1 * x.2) * f (p ^ (k + 1) * m / (x.1 * x.2))), Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hpd : p.Coprime d := hpm.coprime_dvd_right hdm
  change (∑ j ∈ (p ^ (k + 1)).divisors, μ (j * d) * f (p ^ (k + 1) * m / (j * d))) = _
  rw [Nat.sum_divisors_prime_pow hp]
  have hmu (j : ℕ) : μ (p ^ j * d) = μ (p ^ j) * μ d :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hpd.pow_left j)
  simp_rw [hmu]
  rw [show k + 1 + 1 = k + 2 by rfl, Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : (∑ j ∈ range k, μ (p ^ (j + 1 + 1)) * μ d *
      f (p ^ (k + 1) * m / (p ^ (j + 1 + 1) * d))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    simp
  rw [hzero]
  simp only [zero_add, pow_zero, one_mul, pow_one, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]
  have hdiv : p ^ (k + 1) * m / (p * d) = p ^ k * (m / d) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_mul_left _ _ hp.pos, Nat.mul_div_assoc _ hdm]
  rw [hdiv, Nat.mul_div_assoc _ hdm]
  ring

theorem exact_denominator {n s : ℤ} (hn : n ≠ 0)
    (h₂ : 4 * n ^ 2 ∣ s) (h₃ : 4 * n ^ 3 ∣ 3 * s) :
    n ∣ s / (4 * n) ∧ n ^ 2 ∣ 3 * (s / (4 * n)) := by
  have hbase : 4 * n ∣ s := by
    refine dvd_trans ⟨n, by ring⟩ h₂
  have hne : (4 : ℤ) * n ≠ 0 := mul_ne_zero (by decide) hn
  have hcancel : 4 * n * (s / (4 * n)) = s := Int.mul_ediv_cancel' hbase
  constructor
  · apply (mul_dvd_mul_iff_left hne).mp
    rw [hcancel, show 4 * n * n = 4 * n ^ 2 by ring]
    exact h₂
  · apply (mul_dvd_mul_iff_left hne).mp
    rw [show 4 * n * (3 * (s / (4 * n))) = 3 * (4 * n * (s / (4 * n))) by ring,
      hcancel, show 4 * n * n ^ 2 = 4 * n ^ 3 by ring]
    exact h₃

theorem scaled_of_prime_power_bounds {n : ℕ} (hn : n ≠ 0) (r : ℕ) {s : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ^ (r * n.factorization p + if p = 2 then 2 else 0) ∣ s) :
    4 * (n : ℤ) ^ r ∣ s := by
  by_cases hs : s = 0
  · simp [hs]
  have hnat : 4 * n ^ r ∣ s.natAbs := by
    apply (Nat.factorization_prime_le_iff_dvd (by positivity)
      (Int.natAbs_ne_zero.mpr hs)).mp
    intro p hp
    have hdiv : p ^ (r * n.factorization p + if p = 2 then 2 else 0) ∣ s.natAbs := by
      apply Int.natCast_dvd_natCast.mp
      simpa using Int.dvd_natAbs.mpr (h p hp)
    have h₄ : (4 : ℕ).factorization p = if p = 2 then 2 else 0 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.prime_two.factorization_pow, Finsupp.single_apply]
      simp [eq_comm]
    rw [Nat.factorization_mul (by decide) (pow_ne_zero _ hn), Finsupp.add_apply,
      h₄, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, add_comm]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hs)).mp hdiv
  simpa using Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hnat)

theorem four_dvd_S (n : ℕ) : (4 : ℤ) ∣ OMA.S_oeis_a028576.S n := by
  unfold OMA.S_oeis_a028576.S
  apply Finset.dvd_sum
  intro d hd
  have heven := Nat.two_dvd_centralBinom_of_one_le (Nat.pos_of_mem_divisors hd)
  rw [Nat.centralBinom_eq_two_mul_choose] at heven
  have heven' : (2 : ℤ) ∣ ((2 * d).choose d : ℤ) := by exact_mod_cast heven
  have hpow : (4 : ℤ) ∣ ((2 * d).choose d : ℤ) ^ 2 := by
    norm_num at *
    exact pow_dvd_pow_of_dvd heven' 2
  exact dvd_mul_of_dvd_right hpow _

/-- The two divisibility bounds for differences at odd primes. -/
def H1 : Prop := ∀ p k d : ℕ, p.Prime → p ≠ 2 →
  let x := p ^ (k + 1) * d
  let y := p ^ k * d
  let difference := ((2 * x).choose x : ℤ) ^ 2 - ((2 * y).choose y : ℤ) ^ 2
  (p : ℤ) ^ (2 * (k + 1)) ∣ difference ∧
  (p : ℤ) ^ (3 * (k + 1)) ∣ 3 * difference

/-- The strengthened bound for differences at the prime two. -/
def H2 : Prop := ∀ k d : ℕ,
  let x := 2 ^ (k + 1) * d
  let y := 2 ^ k * d
  (2 : ℤ) ^ (3 * (k + 1) + 2) ∣
    ((2 * x).choose x : ℤ) ^ 2 - ((2 * y).choose y : ℤ) ^ 2

theorem local_bounds (odd : H1) (two : H2)
    {n : ℕ} (hn : n ≠ 0) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ^ (2 * n.factorization p + if p = 2 then 2 else 0) ∣ OMA.S_oeis_a028576.S n ∧
    (p : ℤ) ^ (3 * n.factorization p + if p = 2 then 2 else 0) ∣ 3 * OMA.S_oeis_a028576.S n := by
  cases hk : n.factorization p with
  | zero =>
    by_cases h : p = 2
    · subst p
      norm_num
      exact ⟨four_dvd_S n, dvd_mul_of_dvd_right (four_dvd_S n) _⟩
    · simp [h]
  | succ k =>
    let m := n / p ^ n.factorization p
    have hpm : p.Coprime m := Nat.coprime_ordCompl hp hn
    have hnm : p ^ (k + 1) * m = n := by
      rw [← hk]
      exact Nat.ordProj_mul_ordCompl_eq_self n p
    let B (x : ℕ) : ℤ := ((2 * x).choose x : ℤ) ^ 2
    let difference (d : ℕ) := B (p ^ (k + 1) * d) - B (p ^ k * d)
    have hS : OMA.S_oeis_a028576.S n =
        ∑ d ∈ m.divisors, μ d * difference (m / d) := by
      calc
        OMA.S_oeis_a028576.S n = (∑ d ∈ n.divisors, μ d * B (n / d)) := reindex_S n
        _ = (∑ d ∈ (p ^ (k + 1) * m).divisors, μ d * B (p ^ (k + 1) * m / d)) :=
          congrArg (fun a : ℕ => ∑ d ∈ a.divisors, μ d * B (a / d)) hnm.symm
        _ = _ := numerator_prime_power B hp hpm k
    by_cases h : p = 2
    · subst p
      simp only [Nat.cast_ofNat, if_true]
      have hstrong : (2 : ℤ) ^ (3 * (k + 1) + 2) ∣ OMA.S_oeis_a028576.S n := by
        rw [hS]
        exact Finset.dvd_sum fun d _ => dvd_mul_of_dvd_right (two k (m / d)) _
      exact ⟨dvd_trans (pow_dvd_pow _ (by omega)) hstrong, dvd_mul_of_dvd_right hstrong _⟩
    · simp only [if_neg h, add_zero]
      constructor
      · rw [hS]
        exact Finset.dvd_sum fun d _ => dvd_mul_of_dvd_right (odd p k (m / d) hp h).1 _
      · rw [hS, Finset.mul_sum]
        apply Finset.dvd_sum
        intro d _
        rw [mul_left_comm]
        exact dvd_mul_of_dvd_right (odd p k (m / d) hp h).2 _
end OMA.R_oeis_a028576_R1
end
-- STEP oeis-a028576.R1.H1
example : OMA.R_oeis_a028576_R1.H1 := by
  unfold OMA.R_oeis_a028576_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a028576.R1.H1
-- STEP oeis-a028576.R1.H2
example : OMA.R_oeis_a028576_R1.H2 := by
  unfold OMA.R_oeis_a028576_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a028576.R1.H2
-- END oeis-a028576.R1

-- ANC S oeis-a033810
section

/-!
# A033810: Birthday problem

Source: https://oeis.org/A033810
Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of people needed so that the probability of at least two sharing a birthday
out of `n` equally likely days is at least `50%` (offset `1`). The formula
`a(n) = ⌈√(2n log 2) + (3 - 2 log 2)/6 + (9 - 4 (log 2)²)/(72 √(2n log 2)) - 2 (log 2)²/(135 n)⌉`
is known for `n ≤ 10¹⁸` and conjectured to hold for all `n`.

## Encoding

* With `k` people, the probability that all birthdays differ is `∏_{i<k} (n - i)/n`; `a n` is the
  least `k` with `1 - ∏_{i<k} (n - i)/n ≥ 1/2` (computed in `ℝ`; for `k > n` the product is `0`).
* `log` is the natural logarithm; `main` states the formula for every `n ≥ 1`.
-/

namespace OMA.S_oeis_a033810

/-- Probability that `k` people have pairwise distinct birthdays among `n` days. -/
noncomputable def pDistinct (n k : ℕ) : ℝ := ∏ i ∈ Finset.range k, ((n : ℝ) - i) / n

/-- `a n`: the least number of people for which a shared birthday has probability `≥ 1/2`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 / 2 ≤ 1 - pDistinct n k}

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (a n : ℤ) = ⌈Real.sqrt (2 * n * Real.log 2) + (3 - 2 * Real.log 2) / 6 +
        (9 - 4 * Real.log 2 ^ 2) / (72 * Real.sqrt (2 * n * Real.log 2)) -
        2 * Real.log 2 ^ 2 / (135 * n)⌉ := by
  sorry

end OMA.S_oeis_a033810


end

-- BEGIN oeis-a033810.R1
section

/-!
Reduction `oeis-a033810.R1` for A033810 (the birthday-problem threshold).

`a n` is the least `k` with `1 - pDistinct n k ≥ 1/2`, and the claim is `a n = ⌈F n⌉` for every
`n ≥ 1`, where `F` is the standard asymptotic formula. Two structural facts make the problem purely
statistical:

* `pDistinct n ·` is antitone in `k` (each new factor `(n - k)/n` is `≤ 1`), so
  `{k | 1/2 ≤ 1 - pDistinct n k}` is an upward-closed set of naturals;
* hence `a n` is exactly the least element of that set, and `a n = ⌈F n⌉` reduces to the two
  inequalities `1/2 ≤ 1 - pDistinct n ⌈F n⌉` and `1 - pDistinct n (⌈F n⌉ - 1) < 1/2`.

The difficulty then splits by regime, which is what `H1`..`H4` separate:

* `H1`, `H2`: the asymptotic regime `n ≥ 1000`. Here `⌈F n⌉ ≈ √(2 n log 2)` and the margins are
  `Θ(n^{-1/2})`, so one needs the expansion of `log ∏ (1 - i/n)` in powers of `k/n` with explicit
  control of the remainder (Faulhaber sums plus two-sided `log(1-x)` bounds suffice; Stirling is
  not needed), together with the exact expansion error of `F`.
* `H3`, `H4`: the finite regime `n < 1000`. Only 998 cases, but the ceiling of a transcendental
  expression must be decided exactly for each: rational interval arithmetic on `Real.log 2` and
  `Real.sqrt`, with the large margins available there.

Proving all four hypotheses closes the problem; the implication is pure order theory on `sInf`.
-/

namespace OMA.R_oeis_a033810_R1

open OMA.S_oeis_a033810

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → (1:ℝ)/2 ≤ 1 - pDistinct n (Int.ceil (Real.sqrt (2 * n * Real.log 2) + (3 - 2 * Real.log 2) / 6 + (9 - 4 * Real.log 2 ^ 2) / (72 * Real.sqrt (2 * n * Real.log 2)) - 2 * Real.log 2 ^ 2 / (135 * n))).toNat

def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → 1 - pDistinct n ((Int.ceil (Real.sqrt (2 * n * Real.log 2) + (3 - 2 * Real.log 2) / 6 + (9 - 4 * Real.log 2 ^ 2) / (72 * Real.sqrt (2 * n * Real.log 2)) - 2 * Real.log 2 ^ 2 / (135 * n))).toNat - 1) < (1:ℝ)/2

def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 1000 → (1:ℝ)/2 ≤ 1 - pDistinct n (Int.ceil (Real.sqrt (2 * n * Real.log 2) + (3 - 2 * Real.log 2) / 6 + (9 - 4 * Real.log 2 ^ 2) / (72 * Real.sqrt (2 * n * Real.log 2)) - 2 * Real.log 2 ^ 2 / (135 * n))).toNat

def H4 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 1000 → 1 - pDistinct n ((Int.ceil (Real.sqrt (2 * n * Real.log 2) + (3 - 2 * Real.log 2) / 6 + (9 - 4 * Real.log 2 ^ 2) / (72 * Real.sqrt (2 * n * Real.log 2)) - 2 * Real.log 2 ^ 2 / (135 * n))).toNat - 1) < (1:ℝ)/2

lemma pDistinct_zero (n : ℕ) : pDistinct n 0 = 1 := by
  simp [pDistinct]

lemma pDistinct_nonneg (n k : ℕ) : 0 ≤ pDistinct n k := by
  rw [pDistinct]
  by_cases hk : k ≤ n
  · refine Finset.prod_nonneg ?_
    intro i hi
    simp only [Finset.mem_range] at hi
    have hin : i ≤ n := le_trans (le_of_lt hi) hk
    have h1 : ((i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
    have h2 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    exact div_nonneg (by linarith) h2
  · push_neg at hk
    have hmem : n ∈ Finset.range k := Finset.mem_range.mpr hk
    have hzero : (((n : ℝ) - (n : ℝ)) / (n : ℝ)) = 0 := by simp
    exact le_of_eq (Finset.prod_eq_zero hmem hzero).symm

lemma pDistinct_succ_le (n k : ℕ) : pDistinct n (k + 1) ≤ pDistinct n k := by
  have hnonneg : 0 ≤ pDistinct n k := pDistinct_nonneg n k
  have hfac : (((n : ℝ) - (k : ℝ)) / (n : ℝ)) ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsplit : (((n : ℝ) - (k : ℝ)) / (n : ℝ)) = 1 - (k : ℝ) / (n : ℝ) := by
        rw [sub_div, div_self (ne_of_gt hn')]
      have hk0 : 0 ≤ (k : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hn')
      linarith
  calc pDistinct n (k + 1) = pDistinct n k * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by
        simp only [pDistinct, Finset.prod_range_succ]
    _ ≤ pDistinct n k * 1 := by exact mul_le_mul_of_nonneg_left hfac hnonneg
    _ = pDistinct n k := by ring

lemma pDistinct_le_of_le {n k m : ℕ} (h : k ≤ m) : pDistinct n m ≤ pDistinct n k := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact le_trans (pDistinct_succ_le n m) ih

lemma mem_of_le {n k m : ℕ} (hk : (1:ℝ)/2 ≤ 1 - pDistinct n k) (hkm : k ≤ m) :
    (1:ℝ)/2 ≤ 1 - pDistinct n m := by
  have hmono : pDistinct n m ≤ pDistinct n k := pDistinct_le_of_le (n := n) hkm
  linarith
end OMA.R_oeis_a033810_R1
end
-- STEP oeis-a033810.R1.H2
example : OMA.R_oeis_a033810_R1.H2 := by
  unfold OMA.R_oeis_a033810_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a033810.R1.H2
-- STEP oeis-a033810.R1.H3
example : OMA.R_oeis_a033810_R1.H3 := by
  unfold OMA.R_oeis_a033810_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a033810.R1.H3
-- STEP oeis-a033810.R1.H4
example : OMA.R_oeis_a033810_R1.H4 := by
  unfold OMA.R_oeis_a033810_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a033810.R1.H4
-- END oeis-a033810.R1

-- ANC S oeis-a033932
section

/-!
# A033932: Least positive m such that n! + m is prime

Source: https://oeis.org/A033932
Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Conjecture (Amarnath Murthy, OEIS, 2004): no term is a composite number.

## Encoding

* `a n` is the least `m ≥ 1` with `n! + m` prime (it exists since there are infinitely many
  primes); the offset is `0`.
* "Composite" means `> 1` and not prime, so the statement is: every term is `1` or a prime.
* The second sentence of the same comment (a lower bound in terms of `prime(k)`) fails for the
  terms equal to `1` and is not stated here.
-/

namespace OMA.S_oeis_a033932

/-- `a n`: the least positive `m` such that `n! + m` is prime. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ (n.factorial + m).Prime}

theorem main : ∀ n : ℕ, a n = 1 ∨ (a n).Prime := by
  sorry

end OMA.S_oeis_a033932


end

-- BEGIN oeis-a033932.R1
section

-- Reduction oeis-a033932.R1 of OEIS A033932 (least m ≥ 1 with n! + m prime is 1 or a prime)
-- Credit: @marcusbuffett

/-!
# A033932: prime factors of `a(n)` exceed `n`, and the open rest

`a(n)` is the least `m ≥ 1` with `n! + m` prime; Murthy's conjecture is that `a(n)` is `1` or
prime. This separates the elementary part (the same argument as for Fortunate numbers) from the
open part. It is a classical partial result, not progress on the conjecture itself.

* `H1` (proved): `a(n) ≥ 1`; if `a(n) > 1` then every prime factor `q` of `a(n)` satisfies
  `q > n`; and if moreover `a(n)` is composite then `(n + 1)^2 ≤ a(n)`. Proof: `a(n)` lies in its
  defining set since there are infinitely many primes. A prime `q ≤ n` dividing `a(n)` divides
  `n! + a(n)`, which is a prime larger than `q`. A composite `a(n)` has `minFac^2 ≤ a(n)`.
* `H2`: every `a(n) > 1` with all prime factors above `n` (hence, if composite, at least
  `(n + 1)^2`) is prime. This is the open rest; it would follow from a prime in
  `(n! + 1, n! + (n + 1)^2)`.
-/

namespace OMA.R_oeis_a033932_R1

open OMA.S_oeis_a033932

/-- The elementary facts about `a(n)`. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ a n) ∧
  (∀ n : ℕ, 1 < a n → ∀ q : ℕ, q.Prime → q ∣ a n → n < q) ∧
  (∀ n : ℕ, 1 < a n → ¬ (a n).Prime → (n + 1) ^ 2 ≤ a n)

/-- The open rest. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < a n → (n + 1) ^ 2 ≤ a n → (∀ q : ℕ, q.Prime → q ∣ a n → n < q) → (a n).Prime
end OMA.R_oeis_a033932_R1
end
-- STEP oeis-a033932.R1.H1
example : OMA.R_oeis_a033932_R1.H1 := by
  unfold OMA.R_oeis_a033932_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a033932.R1.H1
-- END oeis-a033932.R1

-- ANC S oeis-a035486
section

/-!
# OEIS A035486: Kimberling's expulsion array; is its main diagonal a permutation?

Source: https://oeis.org/A035486
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Conjecture (stated in the entry, open since 1992): the main diagonal (A007063) `1, 3, 5, 4, 10, 7, 15, …` of Kimberling's
expulsion array A035486 is a permutation of the positive integers.

The array (rows and columns indexed from 1). Row 1 is `1, 2, 3, …`. Row `i+1` is obtained from
row `i = (t₁, t₂, …)` by expelling the diagonal term `tᵢ` and listing
`t_{i+1}, t_{i-1}, t_{i+2}, t_{i-2}, …, t_{2i-1}, t₁, t_{2i}, t_{2i+1}, …`; that is,
entry `j` of row `i+1` is `t_{i+k}` for `j = 2k-1 ≤ 2i-2`, `t_{i-k}` for `j = 2k ≤ 2i-2`, and
`t_{j+1}` for `j ≥ 2i-1`. (This reproduces the data `1, 3, 5, 4, 10, 7, 15, 8, …`.)
Rows are encoded as functions on `ℕ` with column `j` at index `j - 1`.
-/

namespace OMA.S_oeis_a035486

/-- Row `i + 1` from row `i` (0-indexed columns; `i ≥ 1` is the row number). -/
def nextRow (i : ℕ) (t : ℕ → ℕ) : ℕ → ℕ := fun c =>
  let j := c + 1
  if j ≤ 2 * i - 2 then
    (if j % 2 = 1 then t (i + (j + 1) / 2 - 1) else t (i - j / 2 - 1))
  else t (j + 1 - 1)

/-- Row `i` of the expulsion array (`i ≥ 1`; row `0` is unused and equals row 1). -/
def row : ℕ → ℕ → ℕ
  | 0 => fun c => c + 1
  | 1 => fun c => c + 1
  | (i + 2) => nextRow (i + 1) (row (i + 1))

/-- The main diagonal `a(i) = T(i, i)`, `i ≥ 1`. -/
def diag (i : ℕ) : ℕ := row i (i - 1)

/-- Kimberling's conjecture: `i ↦ T(i, i)` is a bijection of the positive integers. -/
theorem main :
    Set.BijOn diag {i : ℕ | 1 ≤ i} {n : ℕ | 1 ≤ n} := by
  sorry

end OMA.S_oeis_a035486


end

-- BEGIN oeis-a035486.R1
section

/-! # Reduction oeis-a035486.R1 - bijection = maps + injective + surjective

The Kimberling diagonal conjecture `Set.BijOn diag {i | 1 ≤ i} {n | 1 ≤ n}`
splits into its three definitional components:

* `H1` : the diagonal stays positive on positive indices (provable by induction
  on the row construction: every row entry is a positive integer).
* `H2` : the diagonal is injective.
* `H3` : the diagonal reaches every positive integer. -/

namespace OMA.R_oeis_a035486_R1

/-- The diagonal only takes positive values on positive indices. -/
def H1 : Prop :=
  Set.MapsTo OMA.S_oeis_a035486.diag {i : ℕ | 1 ≤ i} {n : ℕ | 1 ≤ n}

/-- The diagonal is injective on positive indices. -/
def H2 : Prop :=
  Set.InjOn OMA.S_oeis_a035486.diag {i : ℕ | 1 ≤ i}

/-- The diagonal reaches every positive integer. -/
def H3 : Prop :=
  Set.SurjOn OMA.S_oeis_a035486.diag {i : ℕ | 1 ≤ i} {n : ℕ | 1 ≤ n}
end OMA.R_oeis_a035486_R1
end
-- STEP oeis-a035486.R1.H2
example : OMA.R_oeis_a035486_R1.H2 := by
  unfold OMA.R_oeis_a035486_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a035486.R1.H2
-- END oeis-a035486.R1

-- ANC S oeis-a037059
section

/-!
# OEIS A037059: Smallest Prime Containing Exactly n 3's

Source: https://oeis.org/A037059
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Draft from an earlier generic agent run; audited against the source and checked by this agent.

Let $a(n)$ be the smallest prime whose base-10 representation contains exactly $n$
occurrences of the digit $3$.

Conjecture: For every $n \ge 0$ with $n \ne 1$, $a(n)$ equals $\lfloor 10^{n+1}/3 \rfloor$
with one of its $n+1$ digits $3$ replaced by a digit in $\{1, 2, 4, 5, 7, 8\}$.
-/

namespace OMA.S_oeis_a037059

/-- Number of occurrences of digit `d` in the base-10 representation of `p`. -/
def countDigit (d p : ℕ) : ℕ :=
  (Nat.digits 10 p).count d

/-- `IsLeastPrimeWithDigits d n p` holds when `p` is the smallest prime with exactly `n`
occurrences of base-10 digit `d`. -/
def IsLeastPrimeWithDigits (d n p : ℕ) : Prop :=
  Nat.Prime p ∧ countDigit d p = n ∧
    ∀ q < p, Nat.Prime q → countDigit d q ≠ n

theorem main :
    ∀ n p : ℕ, n ≠ 1 → IsLeastPrimeWithDigits 3 n p →
      ∃ k c : ℕ, k ≤ n ∧ c ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) ∧
        (p : ℤ) = ((10 ^ (n + 1) / 3 : ℕ) : ℤ) + ((c : ℤ) - 3) * (10 : ℤ) ^ k := by
  sorry

end OMA.S_oeis_a037059


end

-- BEGIN oeis-a037059.R1
section

/-! # Reduction oeis-a037059.R1 - least prime with n 3's: candidate + uniqueness

The conjecture: for `n ≠ 1`, the smallest prime containing exactly `n` digits
`3` equals `⌊10^(n+1)/3⌋` with one digit `3` replaced by a `c ∈ {1,2,4,5,7,8}`.
The statement quantifies over every `p` that is the least prime with `n`
digits `3`; a least element of a set of naturals is unique, so the claim is
pinned on one concrete candidate. Split:

* `H1` : the conjectured candidate (the near-repunit with one digit swapped)
  IS the least prime with `n` digits `3` — the full content of the
  conjecture, now attached to an explicit number.
* `H2` : two least primes with `n` digits `3` coincide — provable: each
  minimality clause forbids strict inequality in both directions. -/

namespace OMA.R_oeis_a037059_R1

/-- The conjectured near-repunit is the least prime with `n` digits `3`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≠ 1 → ∃ k c q : ℕ, k ≤ n ∧ c ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) ∧
    (q : ℤ) = ((10 ^ (n + 1) / 3 : ℕ) : ℤ) + ((c : ℤ) - 3) * (10 : ℤ) ^ k ∧
    OMA.S_oeis_a037059.IsLeastPrimeWithDigits 3 n q

/-- The least prime with `n` digits `3` is unique. -/
def H2 : Prop :=
  ∀ n p q : ℕ, OMA.S_oeis_a037059.IsLeastPrimeWithDigits 3 n p →
    OMA.S_oeis_a037059.IsLeastPrimeWithDigits 3 n q → p = q
end OMA.R_oeis_a037059_R1
end
-- STEP oeis-a037059.R1.H2
example : OMA.R_oeis_a037059_R1.H2 := by
  unfold OMA.R_oeis_a037059_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a037059.R1.H2
-- END oeis-a037059.R1

-- ANC S oeis-a038711
section

/-!
# OEIS A038711: Fortune's Conjecture (Primorial + m Prime)

Source: https://oeis.org/A038711
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Let $P_n = \prod_{i=1}^{n} p_i$ be the $n$-th primorial (product of the first $n$ primes),
and let $a(n)$ be the smallest integer $m \ge 1$ such that $P_n + m$ is prime.

Fortune's Conjecture: No term $a(n)$ is composite (i.e., for every $n \ge 1$, $a(n)$ is
either $1$ or prime; equivalently, for $m > 1$ minimal with $P_n + m$ prime, $m$ is prime).
-/

namespace OMA.S_oeis_a038711

/-- The `n`-th primorial `p_1 * p_2 * ... * p_n`. -/
noncomputable def primorial (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- `IsLeastPrimeOffset n m` holds when `m ≥ 1` is minimal with `primorial n + m` prime. -/
def IsLeastPrimeOffset (n m : ℕ) : Prop :=
  1 ≤ m ∧ Nat.Prime (primorial n + m) ∧
    ∀ k, 1 ≤ k → k < m → ¬ Nat.Prime (primorial n + k)

theorem main :
    ∀ n m : ℕ, 1 ≤ n → IsLeastPrimeOffset n m → m = 1 ∨ Nat.Prime m := by
  sorry

end OMA.S_oeis_a038711


end

-- BEGIN oeis-a038711.R1
section

/-!
Reduction oeis-a038711.R1: Fortune's conjecture for `P_n + m`, split at `p_{n+1}²`.

Let `P_n = p_1 ⋯ p_n` and let `m ≥ 1` be least with `P_n + m` prime.  A prime factor `q` of `m`
among `p_1, …, p_n` would divide `P_n` and so the prime `P_n + m > q`, which is impossible.  Hence
every prime factor of `m` is at least `p_{n+1}` (in Lean, `Nat.nth Nat.Prime n`), and a composite
`m` satisfies `m ≥ (minFac m)² ≥ p_{n+1}²`.  That classical sieve observation is H1.

H2 is the open core: the least offset is below `p_{n+1}²`, i.e. there is a prime in
`(P_n, P_n + p_{n+1}²)`.
-/

namespace OMA.R_oeis_a038711_R1

open OMA.S_oeis_a038711

/-- The least offset is `1`, a prime, or at least `p_{n+1}²`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → IsLeastPrimeOffset n m → m = 1 ∨ m.Prime ∨ (Nat.nth Nat.Prime n) ^ 2 ≤ m

/-- The least offset is below `p_{n+1}²`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → IsLeastPrimeOffset n m → m < (Nat.nth Nat.Prime n) ^ 2
end OMA.R_oeis_a038711_R1
end
-- STEP oeis-a038711.R1.H1
example : OMA.R_oeis_a038711_R1.H1 := by
  unfold OMA.R_oeis_a038711_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a038711.R1.H1
-- END oeis-a038711.R1

-- ANC S oeis-a039508
section

/-!
# OEIS A039508: the `3x + 5` problem

Source: https://oeis.org/A039508
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

A039508 counts the (conjectural) minimum points of the `3x + (2n+1)` problems. The entry records
the conjecture that in the `3x + 5` problem (`x ↦ x/2` if `x` is even, `3x + 5` if `x` is odd)
every positive integer eventually reaches one of `1, 5, 19, 23, 187, 347`.

Conventions:
* Positive integers `x ≥ 1`; "reaches" means some iterate equals one of the six values.
-/

namespace OMA.S_oeis_a039508

/-- The `3x + 5` map. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 5

/-- Every positive integer reaches one of `1, 5, 19, 23, 187, 347`. -/
theorem main : ∀ x : ℕ, 1 ≤ x → ∃ i : ℕ, T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a039508


end

-- BEGIN oeis-a039508.R1
section

/-! The 3x + 5 problem split by residue classes modulo 2^10 (a Terras-type descent theorem).

On the class `x = 2^10 a + r` the first iterates are affine in `a`: while fewer than ten
halvings have occurred, the parity of the iterate is that of the iterate of `r`, and the
iterate equals `3^o 2^(10-h) a + T^j(r)` after `o` odd steps and `h` halvings. For all but
64 of the 1024 classes this affine form drops below `x` (`3^o < 2^h` plus a bound on the
constant) for every `a ≥ 1`, and the start `x = r` itself descends or meets the six cycle
values. That is `H1`: about 93.8 percent of all starts have an iterate below themselves or in
the set. It is a classical density statement, not progress on the conjecture.

`H2` is the open rest: descent for the 64 residue classes listed there. With strong induction
the two give the conjecture.
-/

namespace OMA.R_oeis_a039508_R1

open OMA.S_oeis_a039508

/-- Starts outside the 64 listed classes modulo 1024 descend or reach the cycle values. -/
def H1 : Prop := ∀ x : ℕ, 1 ≤ x →
    x % 1024 ∉ ({3, 7, 11, 27, 43, 59, 91, 99, 123, 131, 135, 155, 171, 187, 199,
      231, 235, 251, 259, 263, 267, 283, 299, 315, 323, 347, 355, 379, 387, 391, 427, 443, 455,
      491, 507, 515, 523, 539, 555, 571, 579, 611, 635, 643, 647, 667, 683, 699, 743, 747, 763,
      771, 775, 795, 835, 859, 891, 903, 923, 939, 955, 967, 999, 1019} : Finset ℕ) →
    ∃ i : ℕ, T^[i] x < x ∨ T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)

/-- The open rest: the 64 residue classes modulo 1024 without an affine descent. -/
def H2 : Prop := ∀ x : ℕ, 1 ≤ x →
    x % 1024 ∈ ({3, 7, 11, 27, 43, 59, 91, 99, 123, 131, 135, 155, 171, 187, 199,
      231, 235, 251, 259, 263, 267, 283, 299, 315, 323, 347, 355, 379, 387, 391, 427, 443, 455,
      491, 507, 515, 523, 539, 555, 571, 579, 611, 635, 643, 647, 667, 683, 699, 743, 747, 763,
      771, 775, 795, 835, 859, 891, 903, 923, 939, 955, 967, 999, 1019} : Finset ℕ) →
    ∃ i : ℕ, T^[i] x < x ∨ T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)

lemma T_pos (x : ℕ) (hx : 1 ≤ x) : 1 ≤ T x := by
  unfold T
  split_ifs with h <;> omega

lemma iter_pos (i x : ℕ) (hx : 1 ≤ x) : 1 ≤ T^[i] x := by
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact T_pos _ ih
end OMA.R_oeis_a039508_R1
end
-- STEP oeis-a039508.R1.H1
example : OMA.R_oeis_a039508_R1.H1 := by
  unfold OMA.R_oeis_a039508_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a039508.R1.H1
-- END oeis-a039508.R1

-- ANC S oeis-a039825
section

/-!
# OEIS A039825: exponents of a `q`-series

Source: https://oeis.org/A039825
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n) = ⌊(n² + n + 8)/4⌋` (`n ≥ 0`): `2, 2, 3, 5, 7, 9, 12, 16, 20, …`. Conjecture (OEIS entry):
apart from the first term, the terms are the exponents in the expansion of
`∑_{n ≥ 1} q^(3n) ∏_{k ≥ 2n} (1 - q^k) = q³ - q⁵ - q⁷ + q⁹ + q¹² - q¹⁶ - q²⁰ + ⋯`.

Conventions:
* "The exponents in the expansion" are the `m` with nonzero coefficient. The coefficient of `q^m`
  only involves the summands with `3n ≤ m` and the factors with `k ≤ m`, so it is computed from
  finite products. "Apart from the first term" (`a(0) = 2`; `a(1) = 2` as well) means the set of
  exponents is `{a(n) | n ≥ 2}`.
-/

namespace OMA.S_oeis_a039825

open Polynomial

/-- `a(n) = ⌊(n² + n + 8)/4⌋`. -/
def a (n : ℕ) : ℕ := (n ^ 2 + n + 8) / 4

/-- Coefficient of `q^m` in `∑_{n ≥ 1} q^(3n) ∏_{k ≥ 2n} (1 - q^k)`. -/
noncomputable def coeffAt (m : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 m,
    (X ^ (3 * n) * ∏ k ∈ Finset.Icc (2 * n) m, (1 - X ^ k : ℤ[X])).coeff m

/-- The exponents with nonzero coefficient are exactly `a(n)`, `n ≥ 2`. -/
theorem main : ∀ m : ℕ, coeffAt m ≠ 0 ↔ ∃ n : ℕ, 2 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a039825


end

-- BEGIN oeis-a039825.R1
section

/-! The Euler summation and Gauss product reduce the support question to triangular numbers. -/

namespace OMA.R_oeis_a039825_R1

open OMA.S_oeis_a039825
open PowerSeries Classical

private theorem triangle_succ (n : ℕ) :
    (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + n + 1 := by
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h]
  omega

private theorem triangle_strictMono : StrictMono (fun n : ℕ => n * (n + 1) / 2) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [triangle_succ]
  omega

private theorem triangle_ge_three {n : ℕ} (hn : 2 ≤ n) : 3 ≤ n * (n + 1) / 2 :=
  triangle_strictMono.monotone hn

private theorem exponent_of_triangle (n : ℕ) : a n = (n * (n + 1) / 2 + 4) / 2 := by
  unfold a
  have hprod : n ^ 2 + n = n * (n + 1) := by ring
  have he := Nat.even_iff.mp (Nat.even_mul_succ_self n)
  rw [hprod]
  omega

private theorem neighboring_triangles (m : ℕ) (hm : 0 < m) :
    ¬ ((∃ n : ℕ, n * (n + 1) / 2 = 2 * m + 1) ∧
       (∃ n : ℕ, n * (n + 1) / 2 = 2 * m)) := by
  rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
  have hx1 : 1 ≤ x := by
    by_contra! h
    have hx0 : x = 0 := by omega
    subst x
    simp at hx
    omega
  have hxy : x < y := triangle_strictMono.lt_iff_lt.mp (by omega)
  have hh := triangle_strictMono.monotone (show x + 1 ≤ y by omega)
  change (x + 1) * (x + 1 + 1) / 2 ≤ y * (y + 1) / 2 at hh
  rw [triangle_succ, hx, hy] at hh
  omega

private theorem exponent_iff_adjacent (m : ℕ) (hm : 0 < m) :
    (∃ n : ℕ, 2 ≤ n ∧ a n = m + 2) ↔
      (∃ n : ℕ, n * (n + 1) / 2 = 2 * m + 1) ∨ (∃ n : ℕ, n * (n + 1) / 2 = 2 * m) := by
  constructor
  · rintro ⟨n, hn, he⟩
    rw [exponent_of_triangle] at he
    by_cases he' : n * (n + 1) / 2 = 2 * m + 1
    · exact Or.inl ⟨n, he'⟩
    · exact Or.inr ⟨n, by omega⟩
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    all_goals
      have hN : 2 ≤ n := by
        by_contra! h
        interval_cases n <;> norm_num at hn <;> omega
      exact ⟨n, hN, by rw [exponent_of_triangle, hn]; omega⟩

private theorem support_after_difference (m : ℕ) :
    (if ∃ n : ℕ, n * (n + 1) / 2 = 2 * m + 1 then (1 : ℚ) else 0) -
      (if ∃ n : ℕ, n * (n + 1) / 2 = 2 * m then 1 else 0) ≠ 0 ↔
      ∃ n : ℕ, 2 ≤ n ∧ a n = m + 2 := by
  by_cases hm : m = 0
  · subst m
    have h0 : ∃ n : ℕ, n * (n + 1) / 2 = 2 * 0 := ⟨0, by decide⟩
    have h1 : ∃ n : ℕ, n * (n + 1) / 2 = 2 * 0 + 1 := ⟨1, by decide⟩
    rw [if_pos h1, if_pos h0, sub_self]
    constructor
    · intro h
      exact (h rfl).elim
    · rintro ⟨n, hn, he⟩
      have ht := triangle_ge_three hn
      rw [exponent_of_triangle] at he
      omega
  · rw [exponent_iff_adjacent m (by omega)]
    have hd := neighboring_triangles m (by omega)
    by_cases h₁ : ∃ n : ℕ, n * (n + 1) / 2 = 2 * m + 1 <;>
      by_cases h₀ : ∃ n : ℕ, n * (n + 1) / 2 = 2 * m
    · exact (hd ⟨h₁, h₀⟩).elim
    · norm_num [h₁, h₀]
    · norm_num [h₁, h₀]
    · norm_num [h₁, h₀]

private theorem small_coeff (m : ℕ) (hm : m < 2) : coeffAt m = 0 := by
  unfold coeffAt
  apply Finset.sum_eq_zero
  intro n hn
  have hn1 := (Finset.mem_Icc.mp hn).1
  rw [Polynomial.coeff_X_pow_mul']
  simp [show ¬ 3 * n ≤ m by omega]

/-- The finite coefficient form of the odd-index Euler summation after `q = X²`. -/
def H1 : Prop :=
  ∀ m : ℕ,
    let P : ℚ⟦X⟧ := ∏ j ∈ Finset.range (m + 2), (1 - X ^ (2 * (j + 1)))
    let Q : ℚ⟦X⟧ := ∏ j ∈ Finset.range (m + 2), (1 - X ^ (2 * j + 1))
    (coeffAt (m + 2) : ℚ) = coeff (2 * m + 1) ((1 - X) * (P * Q⁻¹))

/-- Gauss's triangular-number identity in degrees unaffected by truncation. -/
def H2 : Prop :=
  ∀ m i : ℕ, i ≤ 2 * m →
    let P : ℚ⟦X⟧ := ∏ j ∈ Finset.range m, (1 - X ^ (2 * (j + 1)))
    let Q : ℚ⟦X⟧ := ∏ j ∈ Finset.range m, (1 - X ^ (2 * j + 1))
    coeff i (P * Q⁻¹) = (if ∃ n : ℕ, n * (n + 1) / 2 = i then (1 : ℚ) else 0)
end OMA.R_oeis_a039825_R1
end
-- STEP oeis-a039825.R1.H1
example : OMA.R_oeis_a039825_R1.H1 := by
  unfold OMA.R_oeis_a039825_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a039825.R1.H1
-- STEP oeis-a039825.R1.H2
example : OMA.R_oeis_a039825_R1.H2 := by
  unfold OMA.R_oeis_a039825_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a039825.R1.H2
-- END oeis-a039825.R1

-- ANC S oeis-a046747
section

/-!
# OEIS A046747: probability that a random 0-1 matrix is singular

Source: https://oeis.org/A046747
`a n` is the number of singular `n × n` `{0,1}`-matrices (over the reals). Conjecture: the
probability `a n / 2^(n²)` that a random such matrix is singular is asymptotic to
`binom(n+1, 2) (1/2)^(n-1)`.

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a046747

open Filter Asymptotics

/-- Number of singular `n × n` matrices with entries in `{0, 1}`. -/
noncomputable def a (n : ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) Bool =>
    (M.map fun b => if b then (1 : ℝ) else 0).det = 0).card

theorem main :
    (fun n : ℕ => (a n : ℝ) / 2 ^ (n ^ 2)) ~[atTop]
      fun n : ℕ => ((n + 1).choose 2 : ℝ) * (1 / 2) ^ (n - 1) := by
  sorry

end OMA.S_oeis_a046747


end

-- BEGIN oeis-a046747.R1
section

/-!
The lower estimate follows by counting matrices with two equal rows or two
equal columns and bounding their pairwise overlaps. The upper estimate is
the separate singularity bound of Hu, Song and Wu, arXiv:2609.39463v2,
Corollary 1.2, specialized to uniform entries in {0,1}.
-/

namespace OMA.R_oeis_a046747_R1

open Filter Asymptotics OMA.S_oeis_a046747
open scoped Topology

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 1 - ε ≤
    ((a n : ℝ) / 2 ^ (n ^ 2)) / (((n + 1).choose 2 : ℝ) * (1 / 2) ^ (n - 1))

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ((a n : ℝ) / 2 ^ (n ^ 2)) / (((n + 1).choose 2 : ℝ) * (1 / 2) ^ (n - 1)) ≤ 1 + ε
end OMA.R_oeis_a046747_R1
end
-- STEP oeis-a046747.R1.H1
example : OMA.R_oeis_a046747_R1.H1 := by
  unfold OMA.R_oeis_a046747_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a046747.R1.H1
-- END oeis-a046747.R1

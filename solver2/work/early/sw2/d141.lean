import Mathlib
import FormalConjectures.Mathoverflow.«75792»
import FormalConjectures.OEIS.«100800»
import FormalConjectures.OEIS.«101779»
import FormalConjectures.OEIS.«105210»
import FormalConjectures.OEIS.«105720»
import FormalConjectures.Paper.MonochromaticQuantumGraph
import FormalConjectures.Wikipedia.Mersenne
import FormalConjectures.Wikipedia.Mills
import FormalConjectures.Wikipedia.MoserWorm
import FormalConjectures.Wikipedia.MovingSofa
set_option maxHeartbeats 40000

-- ANC R Mathoverflow75792.complexity_two_pow.R1
section

-- Reduction Mathoverflow75792.complexity_two_pow.R1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1

/-- Proved upper bound: `2^n` is reachable in `2*n` steps (upstream `Reachable.pow`). -/
def H1 : Prop := ∀ n : ℕ, 0 < n → Mathoverflow75792.Reachable (2 ^ n) (2 * n)

/-- Open minimality: no `n' < 2*n` reaches `2^n`. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ∀ n' < 2 * n, ¬ Mathoverflow75792.Reachable (2 ^ n) n'
end OMA.R_Mathoverflow75792_complexity_two_pow_R1
end

-- BEGIN Mathoverflow75792.complexity_two_pow.R1.H2.R1
section

/-!
Reduction of step Mathoverflow75792.complexity_two_pow.R1.H2 (`‖2^n‖ ≥ 2n`).

Look at the last operation of an expression of `2^n` with fewer than `2n` ones, by strong induction on `n`.
* Product `2^n = x * y` with `x, y < 2^n`: both factors are smaller powers of two, and induction gives
  at least `2i + 2(n-i)` ones.
* Sum `2^n = x + y` with `x ≤ y`: Selfridge's bound `m^3 ≤ 3^k` (H1) gives `(x*y)^3 ≤ 3^(2n-1)`, and
  `y ≥ 2^(n-1)`, so `8^(n-1) * x^3 ≤ 3^(2n-1)`, i.e. `x ≲ 1.04^n`.
So the only possible counterexamples are `2^n = x + (2^n - x)` with a tiny summand `x` (for `n ≤ 9` only `x = 1`),
which is the open core H2. H2 may use the conjecture for smaller exponents.
-/

-- Reduction Mathoverflow75792.complexity_two_pow.R1.H2.R1 of step Mathoverflow75792.complexity_two_pow.R1.H2
-- Splits `‖2^n‖ ≥ 2n` into Selfridge's lower bound and the additive case with a tiny summand.

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1

open Mathoverflow75792

/-- Selfridge's bound (known): a number reachable with `k` ones satisfies `m^3 ≤ 3^k`, i.e. `‖m‖ ≥ 3 log₃ m`. -/
def H1 : Prop := ∀ m k : ℕ, Reachable m k → m ^ 3 ≤ 3 ^ k

/-- Open core: a sum `x + y = 2^n` with a tiny summand `x` (`8^(n-1) * x^3 ≤ 3^(2n-1)`) needs at least `2n` ones,
given the conjecture for every smaller exponent. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ i : ℕ, 0 < i → i < n → ∀ k < 2 * i, ¬ Reachable (2 ^ i) k) →
    ∀ x y a b : ℕ, x + y = 2 ^ n → x ≤ y → 8 ^ (n - 1) * x ^ 3 ≤ 3 ^ (2 * n - 1) →
      Reachable x a → Reachable y b → 2 * n ≤ a + b
end OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1
end
-- STEP Mathoverflow75792.complexity_two_pow.R1.H2.R1.H1
example : OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1.H1 := by
  unfold OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Mathoverflow75792.complexity_two_pow.R1.H2.R1.H1
-- END Mathoverflow75792.complexity_two_pow.R1.H2.R1

-- BEGIN Mersenne.new_mersenne_conjecture.R1
section

-- Credit: @PetrouilFan
-- Reduction of the New Mersenne Conjecture for odd exponents.  The upstream lemma
-- `new_mersenne_conjecture_of_prime` proves the composite-exponent case outright and
-- reduces the whole statement to the prime-exponent case, which is the genuinely open
-- core (upstream variant `new_mersenne_conjecture.variants.prime`).  The two hypotheses
-- are therefore genuinely different regimes, not a restatement of the target.

namespace OMA.R_Mersenne_new_mersenne_conjecture_R1

open Mersenne

-- The open core: odd prime exponents.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → NewMersenneConjectureStatement p

-- The settled regime: odd composite exponents (proved upstream).
def H2 : Prop :=
  ∀ p : ℕ, ¬ p.Prime → Odd p → NewMersenneConjectureStatement p
end OMA.R_Mersenne_new_mersenne_conjecture_R1
end
-- STEP Mersenne.new_mersenne_conjecture.R1.H2
example : OMA.R_Mersenne_new_mersenne_conjecture_R1.H2 := by
  unfold OMA.R_Mersenne_new_mersenne_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Mersenne.new_mersenne_conjecture.R1.H2
-- END Mersenne.new_mersenne_conjecture.R1

-- BEGIN Mersenne.squarefree_mersenne_of_prime.R1
section

-- Reduction Mersenne.squarefree_mersenne_of_prime.R1 of Conjectures about Mersenne primes — squarefree mersenne of prime
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
# Squarefree Mersenne numbers: the Wieferich criterion + the multiplicative-order core

If `p² ∣ M_q = 2^q - 1` with `q` prime, then `p` is a Wieferich prime (lifting the
exponent: the order of `2` modulo `p` and modulo `p²` both equal `q`, and that order divides
`p - 1`). Moreover `p ∣ M_q` forces the multiplicative order of `2` modulo `p` to be exactly
`q`, a prime. So the conjecture reduces to a statement about Wieferich primes alone.

* `H1` (known, textbook; the forward direction of `sq_dvd_mersenne_iff_isWieferichPrime`):
  for primes `q, p`, `p² ∣ M_q` implies `p` is a Wieferich prime.
* `H2` (open core): no Wieferich prime `p` has prime multiplicative order of `2` modulo `p`.
  For the two known Wieferich primes the orders are `364` (for `1093`) and `1755` (for `3511`),
  both composite.

`main` proves that `p ∣ M_q` with `q` prime gives `orderOf (2 : ZMod p) = q`.
-/

namespace OMA.R_Mersenne_squarefree_mersenne_of_prime_R1

/-- A square prime factor of a prime-exponent Mersenne number is a Wieferich prime. -/
def H1 : Prop :=
  ∀ q p : ℕ, q.Prime → p.Prime → p ^ 2 ∣ mersenne q → IsWieferichPrime p

/-- Open core: the multiplicative order of `2` modulo a Wieferich prime is never prime. -/
def H2 : Prop :=
  ∀ p : ℕ, IsWieferichPrime p → ¬ (orderOf (2 : ZMod p)).Prime

/-- If a prime `p` divides `M_q` with `q` prime, then `2` has order `q` modulo `p`. -/
lemma orderOf_two_eq {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hdvd : p ∣ mersenne q) :
    orderOf (2 : ZMod p) = q := by
  haveI := Fact.mk hp
  have hpow : (2 : ZMod p) ^ q = 1 := by
    have h0 : ((mersenne q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    unfold mersenne at h0
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_eq_zero] at h0
    exact h0
  have hne : (2 : ZMod p) ≠ 1 := by
    intro h
    have h' : (1 : ZMod p) + 1 = 1 + 0 := by
      rw [add_zero]
      exact one_add_one_eq_two.trans h
    exact one_ne_zero (add_left_cancel h')
  rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hne
  · exact h
end OMA.R_Mersenne_squarefree_mersenne_of_prime_R1
end
-- STEP Mersenne.squarefree_mersenne_of_prime.R1.H1
example : OMA.R_Mersenne_squarefree_mersenne_of_prime_R1.H1 := by
  unfold OMA.R_Mersenne_squarefree_mersenne_of_prime_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Mersenne.squarefree_mersenne_of_prime.R1.H1
-- END Mersenne.squarefree_mersenne_of_prime.R1

-- BEGIN Mills.exists-prime.R1
section

-- Reduction Mills.exists-prime.R1 of Mills' theorem
-- Credit: @ptc-prover-bot
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Mills' theorem from primes in short intervals

Following W. H. Mills, *A prime-representing function*, Bull. AMS 53 (1947), 604:
* `H1` (Hoheisel–Ingham): every interval `(x, x + C x^θ]` contains a prime, for some `θ < 2/3`
  (Ingham 1937 gives `θ = 5/8`). Since `3θ < 2`, for large `q` it gives a prime `p` with
  `q³ ≤ p` and `p + 1 < (q + 1)³`. This is the only non-elementary input. (The same statement is
  `H1` of `Erdos683.erdos_683.variant.erdos_log.R1`.)
* `H2` (Mills' nested intervals): if `q₀, q₁, …` satisfy `qₙ³ ≤ qₙ₊₁` and `qₙ₊₁ + 1 < (qₙ + 1)³`,
  then `qₙ^(3^-(n+1)) ↑` and `(qₙ + 1)^(3^-(n+1)) ↓` squeeze a real `A > 1` with
  `⌊A^(3^(n+1))⌋ = qₙ` for every `n`.

`main` starts from a prime `q₀` above the threshold of `H1`, builds the chain of primes with `H1`,
and applies `H2`.
-/

namespace OMA.R_Mills_exists_prime_R1

open Real Filter

/-- Hoheisel–Ingham: primes in `(x, x + C x^θ]` for some `θ < 2/3` (Ingham 1937: `θ = 5/8`). -/
def H1 : Prop :=
  ∃ θ : ℝ, θ < 2 / 3 ∧ ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * (x : ℝ) ^ θ

/-- Mills' nested-interval lemma. -/
def H2 : Prop :=
  ∀ q : ℕ → ℕ, (∀ n, 2 ≤ q n) → (∀ n, q n ^ 3 ≤ q (n + 1)) → (∀ n, q (n + 1) + 1 < (q n + 1) ^ 3) →
    ∃ A : ℝ, 1 < A ∧ ∀ n : ℕ, ⌊A ^ (3 ^ (n + 1))⌋₊ = q n

/-- From `H1`: above some `Q₀`, every `q` has a prime `p` with `q³ ≤ p` and `p + 1 < (q + 1)³`. -/
lemma next_prime (h1 : H1) : ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q →
    ∃ p : ℕ, p.Prime ∧ q ^ 3 ≤ p ∧ p + 1 < (q + 1) ^ 3 := by
  obtain ⟨θ, hθ, C, hC⟩ := h1
  set θ' := max θ 0 with hθ'
  set C' := max C 0 with hC'
  have he : 0 < 2 - 3 * θ' := by
    have : θ' < 2 / 3 := max_lt hθ (by norm_num)
    linarith
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_ge ((C' + 1) ^ (1 / (2 - 3 * θ')))
  refine ⟨max Q₀ 2, le_max_right _ _, fun q hq => ?_⟩
  have hq2 : 2 ≤ q := le_trans (le_max_right _ _) hq
  have hq3 : 2 ≤ q ^ 3 - 1 := by
    have : 8 ≤ q ^ 3 := by nlinarith [Nat.pow_le_pow_left hq2 3]
    omega
  obtain ⟨p, hp, hlt, hle⟩ := hC (q ^ 3 - 1) hq3
  refine ⟨p, hp, by omega, ?_⟩
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) < q := by linarith
  have hx1 : (1 : ℝ) ≤ ((q ^ 3 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q ^ 3 - 1)
  have hxq : ((q ^ 3 - 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ 3 := by
    have : q ^ 3 - 1 ≤ q ^ 3 := Nat.sub_le _ _
    exact_mod_cast this
  -- x^θ ≤ q^(3θ')
  have hpow : ((q ^ 3 - 1 : ℕ) : ℝ) ^ θ ≤ (q : ℝ) ^ (3 * θ') := by
    calc ((q ^ 3 - 1 : ℕ) : ℝ) ^ θ ≤ ((q ^ 3 - 1 : ℕ) : ℝ) ^ θ' :=
          rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
      _ ≤ ((q : ℝ) ^ 3) ^ θ' := rpow_le_rpow (by linarith) hxq (le_max_right _ _)
      _ = (q : ℝ) ^ (3 * θ') := by
          rw [← rpow_natCast, ← rpow_mul hq0.le]; norm_num
  -- C' q^(3θ') ≤ q²
  have hQ : (C' + 1) ^ (1 / (2 - 3 * θ')) ≤ (q : ℝ) := by
    have hQq : Q₀ ≤ q := le_trans (le_max_left _ _) hq
    have : (Q₀ : ℝ) ≤ q := by exact_mod_cast hQq
    exact hQ₀.trans this
  have hCq : C' + 1 ≤ (q : ℝ) ^ (2 - 3 * θ') := by
    have h0 : 0 ≤ (C' + 1) ^ (1 / (2 - 3 * θ')) := rpow_nonneg (by positivity) _
    have := rpow_le_rpow h0 hQ he.le
    rwa [← rpow_mul (by positivity), one_div_mul_cancel he.ne', rpow_one] at this
  have hsplit : (q : ℝ) ^ (2 : ℝ) = (q : ℝ) ^ (3 * θ') * (q : ℝ) ^ (2 - 3 * θ') := by
    rw [← rpow_add hq0]; ring_nf
  have hq2' : (q : ℝ) ^ (2 : ℝ) = (q : ℝ) ^ 2 := by norm_cast
  have hpos : 0 ≤ (q : ℝ) ^ (3 * θ') := rpow_nonneg hq0.le _
  have hmain : C' * (q : ℝ) ^ (3 * θ') ≤ (q : ℝ) ^ 2 := by
    rw [← hq2', hsplit]
    nlinarith [mul_le_mul_of_nonneg_left hCq hpos]
  have hCC : C * ((q ^ 3 - 1 : ℕ) : ℝ) ^ θ ≤ C' * (q : ℝ) ^ (3 * θ') := by
    have h0 : 0 ≤ ((q ^ 3 - 1 : ℕ) : ℝ) ^ θ := rpow_nonneg (by linarith) _
    calc C * ((q ^ 3 - 1 : ℕ) : ℝ) ^ θ ≤ C' * ((q ^ 3 - 1 : ℕ) : ℝ) ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ ≤ C' * (q : ℝ) ^ (3 * θ') := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
  have hpR : (p : ℝ) + 1 < ((q : ℝ) + 1) ^ 3 := by
    have hcast : ((q ^ 3 - 1 : ℕ) : ℝ) = (q : ℝ) ^ 3 - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at hle hCC
    have hq2R : (0 : ℝ) < 3 * (q : ℝ) := by linarith
    nlinarith [hmain, hCC]
  exact_mod_cast hpR
end OMA.R_Mills_exists_prime_R1
end
-- STEP Mills.exists-prime.R1.H1
example : OMA.R_Mills_exists_prime_R1.H1 := by
  unfold OMA.R_Mills_exists_prime_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Mills.exists-prime.R1.H1
-- STEP Mills.exists-prime.R1.H2
example : OMA.R_Mills_exists_prime_R1.H2 := by
  unfold OMA.R_Mills_exists_prime_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Mills.exists-prime.R1.H2
-- END Mills.exists-prime.R1

-- BEGIN Mills.irrational.R1
section

/-!
The rational case of Saito's argument, using the exponential approximation for the least
Mills number (Lemma 3.9, equation (3.17)) and Mahler's rational separation theorem
(Theorem 2.5 in Saito, https://arxiv.org/abs/2404.19461).
-/

namespace OMA.R_Mills_irrational_R1

open Filter

/-- Powers of the least Mills number eventually approach integers exponentially closely. -/
def H1 : Prop := ∀ A : ℝ, Mills.IsMinMills A → ∃ γ : ℝ, 0 < γ ∧
  ∀ᶠ k : ℕ in atTop, ∃ z : ℤ,
    |A ^ (3 ^ k : ℕ) - (z : ℝ)| ≤ Real.exp (-γ * ((3 ^ k : ℕ) : ℝ))

/-- Powers of a rational noninteger greater than one eventually avoid every integer. -/
def H2 : Prop := ∀ q : ℚ, (1 : ℝ) < (q : ℝ) → (∀ z : ℤ, (q : ℝ) ≠ (z : ℝ)) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ z : ℤ,
    Real.exp (-ε * (n : ℝ)) < |(q : ℝ) ^ n - (z : ℝ)|

lemma mills_ne_int {A : ℝ} (hA : Mills.IsMinMills A) (z : ℤ) : A ≠ (z : ℝ) := by
  intro h
  have hA1 : 1 < A := hA.1.1
  have hz : 1 < z := by exact_mod_cast (show (1 : ℝ) < (z : ℝ) from h ▸ hA1)
  let a := z.toNat
  have haZ : (a : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have haR : (a : ℝ) = A := by rw [h, ← haZ, Int.cast_natCast]
  have hp : Nat.Prime ⌊A ^ (3 : ℕ)⌋₊ := by
    simpa only [Nat.prime_iff, show ((1 : ℕ+) : ℕ) = 1 from rfl, pow_one] using
      (hA.1.2 (1 : ℕ+))
  rw [← haR, ← Nat.cast_pow, Nat.floor_natCast] at hp
  exact Nat.Prime.not_prime_pow (by norm_num : 2 ≤ (3 : ℕ)) hp
end OMA.R_Mills_irrational_R1
end
-- STEP Mills.irrational.R1.H1
example : OMA.R_Mills_irrational_R1.H1 := by
  unfold OMA.R_Mills_irrational_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Mills.irrational.R1.H1
-- STEP Mills.irrational.R1.H2
example : OMA.R_Mills_irrational_R1.H2 := by
  unfold OMA.R_Mills_irrational_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Mills.irrational.R1.H2
-- END Mills.irrational.R1

-- BEGIN MonochromaticQuantumGraph.eqSystem6_no_solution_ge3.R1
section

/-!
Six vertices, complex amplitudes and arbitrary local dimension at least three.
Restricting the endpoint colours commutes with every perfect-matching term.
The remaining tasks concern just the six-vertex, three-colour equations.

H1 is the monochromatic-edge obstruction. H2 is the removal of bichromatic
edges in a hypothetical solution, stated only on oriented pairs u < v that
actually occur in the equations. The second is the rigidity route proposed
in Lemma 4.2 of R. Rajasekaran's two-replica manuscript. In particular
these targets do not assert nonexistence for arbitrary many colours.

Prior work: algal/krenn-gu-6x3-certificate (c04696e) already supplies a
three-colour nonexistence certificate using native evaluation. The author's
explainer explicitly notes the colour-restriction consequence for D > 3.
This is a contribution to the checker-compatible formalization, without
a discovery priority claim. Credit for this reduction: @shunyaekam.
-/

open MonochromaticQuantumGraph

namespace OMA.R_MonochromaticQuantumGraph_eqSystem6_no_solution_ge3_R1

def H1 : Prop :=
  ∀ W : WeightsN 6 3 ℂ,
    (∀ e : EdgeN 6 3, e.u < e.v → e.i ≠ e.j → W e = 0) →
    ¬ EqSystemN 6 3 W

def H2 : Prop :=
  ∀ W : WeightsN 6 3 ℂ, EqSystemN 6 3 W →
    ∀ e : EdgeN 6 3, e.u < e.v → e.i ≠ e.j → W e = 0

lemma three_colours {D : ℕ} (hD : 3 ≤ D) (W : WeightsN 6 D ℂ)
    (hW : EqSystemN 6 D W) : ∃ U : WeightsN 6 3 ℂ, EqSystemN 6 3 U := by
  let embed : Fin 3 → Fin D := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hD⟩
  have hEq (i j : Fin 3) : embed i = embed j ↔ i = j := by
    simp only [Fin.ext_iff, embed]
  let U : WeightsN 6 3 ℂ := fun e => W (mkEdge e.u e.v (embed e.i) (embed e.j))
  refine ⟨U, ?_⟩
  intro σ
  have h := hW (fun v => embed (σ v))
  have hsum : pmSumN 6 3 U σ = pmSumN 6 D W (fun v => embed (σ v)) := by
    rfl
  have hmono : allEqual (fun v : V 6 => embed (σ v)) ↔ allEqual σ := by
    simp [allEqual, allEqualList, vertices, hEq]
  rw [hsum]
  simpa only [hmono] using h
end OMA.R_MonochromaticQuantumGraph_eqSystem6_no_solution_ge3_R1
end
-- STEP MonochromaticQuantumGraph.eqSystem6_no_solution_ge3.R1.H1
example : OMA.R_MonochromaticQuantumGraph_eqSystem6_no_solution_ge3_R1.H1 := by
  unfold OMA.R_MonochromaticQuantumGraph_eqSystem6_no_solution_ge3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP MonochromaticQuantumGraph.eqSystem6_no_solution_ge3.R1.H1
-- STEP MonochromaticQuantumGraph.eqSystem6_no_solution_ge3.R1.H2
example : OMA.R_MonochromaticQuantumGraph_eqSystem6_no_solution_ge3_R1.H2 := by
  unfold OMA.R_MonochromaticQuantumGraph_eqSystem6_no_solution_ge3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP MonochromaticQuantumGraph.eqSystem6_no_solution_ge3.R1.H2
-- END MonochromaticQuantumGraph.eqSystem6_no_solution_ge3.R1

-- ANC R MoserWorm.mosers_worm_problem_upper_bound.R1
section

/-!
# A finite-placement reduction for Moser’s worm upper bound

The fixed rational triangle contains the scaled triangle of Deng (arXiv:2609.04591).
Compactness turns the finite placements into a single placement for the worm.
The cover can then be enlarged to the exact area in the pinned statement.
Thanks to @PABixn for the exact-area padding idea.
-/

open EuclideanGeometry MeasureTheory Set
open scoped ENNReal

namespace OMA.R_MoserWorm_mosers_worm_problem_upper_bound_R1

private theorem covered_of_finite {T : Set ℝ²} (hT : IsCompact T)
    (hFinite : ∀ (s : Finset (Set.Icc (0 : ℝ) 1)) (g : ↥s → ℝ²),
      LipschitzWith 1 g →
      ∃ (e : ℝ² ≃ₗᵢ[ℝ] ℝ²) (v : ℝ²), e.toLinearEquiv.det = 1 ∧
        ∀ t, e (g t) + v ∈ T) :
    T ∈ MoserWorm.WormCovers := by
  classical
  refine ⟨hT.isClosed.measurableSet, ?_⟩
  rintro w ⟨f, hf, rfl⟩
  let Z := Set.Icc (0 : ℝ) 1
  let t₀ : Z := ⟨0, by change (0 : ℝ) ∈ Set.Icc 0 1; norm_num⟩
  let U := (ℝ² →L[ℝ] ℝ²) × ℝ²
  let K : Set U := Metric.closedBall 0 1 ×ˢ T
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hT
  let R (s : Finset Z) : Set U := {p ∈ K |
    (∀ x, ‖p.1 x‖ = ‖x‖) ∧ p.1.det = 1 ∧
    ∀ t ∈ s, p.1 (f t - f t₀) + p.2 ∈ T}
  have hClosed (s : Finset Z) : IsClosed (R s) := by
    have hEval (x : ℝ²) : Continuous fun p : U => p.1 x :=
      (ContinuousLinearMap.apply ℝ ℝ² x).continuous.comp continuous_fst
    have hN : IsClosed {p : U | ∀ x, ‖p.1 x‖ = ‖x‖} := by
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro x
      exact isClosed_eq (hEval x).norm continuous_const
    have hD : IsClosed {p : U | p.1.det = 1} :=
      isClosed_eq (ContinuousLinearMap.continuous_det.comp continuous_fst) continuous_const
    have hM : IsClosed {p : U | ∀ t ∈ s, p.1 (f t - f t₀) + p.2 ∈ T} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        hT.isClosed.preimage ((hEval (f t - f t₀)).add continuous_snd)
    exact hK.isClosed.inter (hN.inter (hD.inter hM))
  have hCompact (s : Finset Z) : IsCompact (R s) :=
    hK.of_isClosed_subset (hClosed s) (fun _ h => h.1)
  have hDirected : Directed (· ⊇ ·) R := by
    intro s₁ s₂
    refine ⟨s₁ ∪ s₂, ?_, ?_⟩
    · intro p h
      exact ⟨h.1, h.2.1, h.2.2.1, fun t ht => h.2.2.2 t (Finset.mem_union_left _ ht)⟩
    · intro p h
      exact ⟨h.1, h.2.1, h.2.2.1, fun t ht => h.2.2.2 t (Finset.mem_union_right _ ht)⟩
  have hNonempty (s : Finset Z) : (R s).Nonempty := by
    let s' := insert t₀ s
    let g : ↥s' → ℝ² := fun t => f t
    have hg : LipschitzWith 1 g := by
      intro a b
      exact hf a.1 b.1
    obtain ⟨e, v, hd, hmem⟩ := hFinite s' g hg
    let L := e.toLinearIsometry.toContinuousLinearMap
    have hNorm : ∀ x, ‖L x‖ = ‖x‖ := e.norm_map
    have hL : L ∈ Metric.closedBall (0 : ℝ² →L[ℝ] ℝ²) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact L.opNorm_le_bound zero_le_one (fun x => by rw [hNorm, one_mul])
    have hv : e (f t₀) + v ∈ T := hmem ⟨t₀, Finset.mem_insert_self ..⟩
    have hdet : L.det = 1 := by
      change LinearMap.det (e.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) = 1
      simpa only [LinearEquiv.coe_det, Units.val_one] using
        (congrArg (fun d : ℝˣ => (d : ℝ)) hd)
    refine ⟨(L, e (f t₀) + v), ⟨⟨hL, hv⟩, hNorm, hdet, ?_⟩⟩
    intro t ht
    change e (f t - f t₀) + (e (f t₀) + v) ∈ T
    rw [map_sub, ← add_assoc, sub_add_cancel]
    exact hmem ⟨t, Finset.mem_insert_of_mem ht⟩
  obtain ⟨⟨L, v⟩, hp⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      R hDirected hNonempty hCompact hClosed
  have hAll (s : Finset Z) : (L, v) ∈ R s := Set.mem_iInter.mp hp s
  let li : ℝ² →ₗᵢ[ℝ] ℝ² := ⟨L.toLinearMap, (hAll ∅).2.1⟩
  let e := li.toLinearIsometryEquiv rfl
  have hd : e.toLinearEquiv.det = 1 := by
    apply Units.ext
    rw [LinearEquiv.coe_det]
    exact (hAll ∅).2.2.1
  have hInv : e.symm.toLinearEquiv.det = 1 := by
    change e.toLinearEquiv.symm.det = 1
    rw [LinearEquiv.det_symm, map_inv, hd, inv_one]
  refine ⟨e.symm, f t₀ - e.symm v, hInv, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine ⟨e (f t - f t₀) + v, ?_, ?_⟩
  · exact (hAll {t}).2.2.2 t (by simp)
  · simp only [map_add, LinearIsometryEquiv.symm_apply_apply]
    abel

theorem triangle_subset_ball :
    {x : ℝ² | 0 ≤ x 1 ∧ |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) ≤ 1} ⊆
      Metric.closedBall 0 2 := by
  intro x hx
  obtain ⟨hy, hxy⟩ := hx
  have hxabs := abs_nonneg (x 0)
  have hxle : |x 0| ≤ 129 / 500 := by linarith
  have hyle : x 1 ≤ 501 / 500 := by linarith
  have hx2 : x 0 ^ 2 ≤ (129 / 500 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ hxabs hxle _
  have hy2 : x 1 ^ 2 ≤ (501 / 500 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hy hyle _
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_two] at hsq
  nlinarith [norm_nonneg x]

theorem triangle_compact :
    IsCompact {x : ℝ² | 0 ≤ x 1 ∧ |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) ≤ 1} := by
  have h0 : Continuous fun x : ℝ² => x 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun x : ℝ² => x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hsum : Continuous fun x : ℝ² =>
      |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) :=
    (h0.abs.div_const _).add (h1.div_const _)
  exact (isCompact_closedBall (0 : ℝ²) 2).of_isClosed_subset
    ((isClosed_le continuous_const h1).inter (isClosed_le hsum continuous_const))
    triangle_subset_ball

theorem deng_triangle_containment :
    let d : ℝ := 82074390584 / 84861020075
    let q : ℝ := Real.sqrt 625565 * d
    {x : ℝ² | 0 ≤ x 1 ∧ |x 0| / (197 / q) + x 1 / (766 / q) ≤ 1} ⊆
      {x : ℝ² | 0 ≤ x 1 ∧ |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) ≤ 1} := by
  dsimp only
  let q := Real.sqrt (625565 : ℝ) * (82074390584 / 84861020075)
  have hRoot : (7909 / 10 : ℝ) ≤ Real.sqrt 625565 := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    norm_num
  have hQ : (7909 / 10 : ℝ) * (82074390584 / 84861020075) ≤ q :=
    mul_le_mul_of_nonneg_right hRoot (by positivity)
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hQ
  have ha : 197 / q ≤ (129 / 500 : ℝ) := by
    apply (div_le_iff₀ hq).2
    linarith
  have hb : 766 / q ≤ (501 / 500 : ℝ) := by
    apply (div_le_iff₀ hq).2
    linarith
  intro x hx
  obtain ⟨hy, hxy⟩ := hx
  refine ⟨hy, ?_⟩
  have hleft := div_le_div_of_nonneg_left (abs_nonneg (x 0)) (by positivity : 0 < 197 / q) ha
  have hright := div_le_div_of_nonneg_left hy (by positivity : 0 < 766 / q) hb
  exact (add_le_add hleft hright).trans hxy

/-- Enlarging a measurable planar set by a width-varying rectangle reaches every
desired volume above its initial volume. -/
theorem exists_measurable_superset_volume_eq {X : Set ℝ²} (hX : MeasurableSet X)
    {b : ℝ≥0∞} (hvol : volume X ≤ b) :
    ∃ Y, X ⊆ Y ∧ MeasurableSet Y ∧ volume Y = b := by
  let rect (t : ℝ) : Set ℝ² :=
    (WithLp.ofLp : ℝ² → Fin 2 → ℝ) ⁻¹' Icc 0 ![t, 1]
  have measurable_rect (t : ℝ) : MeasurableSet (rect t) :=
    measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable
  have volume_rect (t : ℝ) : volume (rect t) = ENNReal.ofReal t := by
    dsimp only [rect]
    rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (measurableSet_Icc (a := (0 : Fin 2 → ℝ)) (b := ![t, 1])).nullMeasurableSet,
      Real.volume_Icc_pi, Fin.prod_univ_two]
    simp
  have rect_mono {s t : ℝ} (hst : s ≤ t) : rect s ⊆ rect t := by
    intro x hx
    change WithLp.ofLp x ∈ Icc (0 : Fin 2 → ℝ) ![s, 1] at hx
    change WithLp.ofLp x ∈ Icc (0 : Fin 2 → ℝ) ![t, 1]
    refine ⟨hx.1, fun i => (hx.2 i).trans ?_⟩
    fin_cases i <;> simp [hst]
  by_cases hb : b = ⊤
  · subst b
    refine ⟨univ, subset_univ _, MeasurableSet.univ, ENNReal.eq_top_of_forall_nnreal_le ?_⟩
    intro r
    simpa only [volume_rect, ENNReal.ofReal_coe_nnreal] using
      (measure_mono (μ := (volume : Measure ℝ²)) (subset_univ (rect (r : ℝ))))
  have hXfin : volume X ≠ ⊤ := ne_of_lt (hvol.trans_lt (lt_top_iff_ne_top.mpr hb))
  have hrfin (t : ℝ) : volume (rect t) ≠ ⊤ := by
    rw [volume_rect]
    exact ENNReal.ofReal_ne_top
  have hufin (t : ℝ) : volume (X ∪ rect t) ≠ ⊤ :=
    measure_union_ne_top hXfin (hrfin t)
  let f (t : ℝ) := (volume : Measure ℝ²).real (X ∪ rect t)
  have hufmono {s t : ℝ} (hst : s ≤ t) : X ∪ rect s ⊆ X ∪ rect t :=
    union_subset_union_right X (rect_mono hst)
  have hfmono {s t : ℝ} (hst : s ≤ t) : f s ≤ f t :=
    measureReal_mono (hufmono hst) (hufin t)
  have hfinc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : f t - f s ≤ t - s := by
    have hsub : (X ∪ rect t) \ (X ∪ rect s) ⊆ rect t \ rect s := by
      intro x hx
      exact ⟨hx.1.resolve_left (fun hxX => hx.2 (Or.inl hxX)),
        fun hxs => hx.2 (Or.inr hxs)⟩
    have h := measureReal_mono (μ := (volume : Measure ℝ²)) hsub
      (measure_ne_top_of_subset sdiff_subset (hrfin t))
    rw [measureReal_sdiff (hufmono hst) (hX.union (measurable_rect s)) (hufin t),
      measureReal_sdiff (rect_mono hst) (measurable_rect s) (hrfin t)] at h
    simpa only [f, measureReal_def, volume_rect, ENNReal.toReal_ofReal hs,
      ENNReal.toReal_ofReal (hs.trans hst)] using h
  have hdist {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      dist (f s) (f t) ≤ dist s t := by
    simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hfmono hst)),
      abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith [hfinc hs hst]
  have hcont : ContinuousOn f (Icc 0 b.toReal) := by
    apply LipschitzOnWith.continuousOn (K := 1)
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simp only [NNReal.coe_one, one_mul]
    rcases le_total s t with hst | hts
    · exact hdist hs.1 hst
    · simpa only [dist_comm] using hdist ht.1 hts
  have hzero : f 0 ≤ b.toReal := by
    refine (measureReal_union_le (μ := (volume : Measure ℝ²)) X (rect 0)).trans ?_
    simpa only [measureReal_def, volume_rect, ENNReal.ofReal_zero, ENNReal.toReal_zero, add_zero]
      using ENNReal.toReal_mono hb hvol
  have hbval : b.toReal ≤ f b.toReal := by
    simpa only [f, measureReal_def, volume_rect, ENNReal.ofReal_toReal hb] using
      (measureReal_mono (μ := (volume : Measure ℝ²)) (subset_union_right : rect b.toReal ⊆
        X ∪ rect b.toReal) (hufin b.toReal))
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc ENNReal.toReal_nonneg hcont ⟨hzero, hbval⟩
  refine ⟨X ∪ rect t, subset_union_left, hX.union (measurable_rect t), ?_⟩
  calc
    volume (X ∪ rect t) = ENNReal.ofReal (f t) := (ENNReal.ofReal_toReal (hufin t)).symm
    _ = b := by rw [ht, ENNReal.ofReal_toReal hb]

/-- A measurable worm cover can be enlarged to any prescribed greater or equal volume. -/
theorem pad_worm_cover (X : Set ℝ²) (hX : X ∈ MoserWorm.WormCovers)
    {b : ℝ≥0∞} (hvol : volume X ≤ b) :
    ∃ Y ∈ MoserWorm.WormCovers, volume Y = b := by
  obtain ⟨hm, hcover⟩ := hX
  obtain ⟨Y, hXY, hmY, hvolY⟩ := exists_measurable_superset_volume_eq hm hvol
  refine ⟨Y, ⟨hmY, ?_⟩, hvolY⟩
  intro w hw
  obtain ⟨e, v, hd, hsub⟩ := hcover w hw
  exact ⟨e, v, hd, hsub.trans (image_mono hXY)⟩

/-- A finite sample of a worm fits in the rational enlargement of Deng’s triangle. -/
def H1 : Prop :=
  ∀ (s : Finset (Set.Icc (0 : ℝ) 1)) (g : ↥s → ℝ²), LipschitzWith 1 g →
    ∃ (e : ℝ² ≃ₗᵢ[ℝ] ℝ²) (v : ℝ²), e.toLinearEquiv.det = 1 ∧
      ∀ t, let x := e (g t) + v
        0 ≤ x 1 ∧ |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) ≤ 1

private theorem ofScientific_eq_ofReal (m e : ℕ) :
    (OfScientific.ofScientific m true e : ENNReal) =
      ENNReal.ofReal (OfScientific.ofScientific m true e : ℝ) := by
  change ((OfScientific.ofScientific m true e : NNReal) : ENNReal) = _
  rw [ENNReal.coe_nnreal_eq, NNReal.coe_ofScientific]

/-- The triangle area is its half-base times its height. -/
def H2 : Prop :=
  volume {x : ℝ² | 0 ≤ x 1 ∧ |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) ≤ 1} =
    ENNReal.ofReal (64629 / 250000 : ℝ)
end OMA.R_MoserWorm_mosers_worm_problem_upper_bound_R1
end

-- BEGIN MoserWorm.mosers_worm_problem_upper_bound.R1.H1.R1
section

/-!
# Support inequalities for polygonal worms

Sorting the sample times bounds the length of the polygonal chain by one.
The placement then follows from a rotation satisfying the support constraints
for Deng's exact triangle and the finite translation criterion. These are
the support formulation in Section 2.2 and the universal cover in Corollary 7.2
of Zhipeng Deng, [Balanced Support Calibrations for Moser's Worm Problem](https://arxiv.org/html/2609.04591v1).
-/

open EuclideanGeometry
open scoped BigOperators

namespace OMA.R_MoserWorm_mosers_worm_problem_upper_bound_R1_H1_R1

private theorem time_telescope {m : ℕ} (t : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, (t i.succ - t i.castSucc)) = t (Fin.last m) - t 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ t, Fin.sum_univ_castSucc t]

private theorem sorted_sample_length {m : ℕ} {s : Finset (Set.Icc (0 : ℝ) 1)}
    (hs : s.card = m + 1) (g : ↥s → ℝ²) (hg : LipschitzWith 1 g) :
    let p := g ∘ s.orderIsoOfFin hs
    (∑ i : Fin m, dist (p i.castSucc) (p i.succ)) ≤ 1 := by
  let f := s.orderIsoOfFin hs
  let t (i : Fin (m + 1)) : ℝ := (f i).val.val
  let p := g ∘ f
  change (∑ i : Fin m, dist (p i.castSucc) (p i.succ)) ≤ 1
  have hStep (i : Fin m) : dist (p i.castSucc) (p i.succ) ≤ t i.succ - t i.castSucc := by
    have hi : i.castSucc ≤ i.succ := Fin.le_iff_val_le_val.mpr (Nat.le_succ _)
    have ht : t i.castSucc ≤ t i.succ := f.monotone hi
    have hd := hg.dist_le_mul (f i.castSucc) (f i.succ)
    simp only [NNReal.coe_one, one_mul] at hd
    change dist (p i.castSucc) (p i.succ) ≤ dist (t i.castSucc) (t i.succ) at hd
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht)] at hd
    linarith only [hd]
  calc
    _ ≤ ∑ i : Fin m, (t i.succ - t i.castSucc) := Finset.sum_le_sum (fun i _ => hStep i)
    _ = t (Fin.last m) - t 0 := time_telescope t
    _ ≤ 1 := by
      have h0 : 0 ≤ t 0 := (f 0).val.property.1
      have h1 : t (Fin.last m) ≤ 1 := (f (Fin.last m)).val.property.2
      linarith only [h0,h1]

/-- Deng's scaled triangle admits a proper orientation satisfying the support
inequalities for every chain of length at most one. -/
def H1 : Prop :=
  ∀ (m : ℕ) (p : Fin (m + 1) → ℝ²),
    (∑ i : Fin m, dist (p i.castSucc) (p i.succ)) ≤ 1 →
    let q : ℝ := Real.sqrt 625565 * (82074390584 / 84861020075)
    ∃ e : ℝ² ≃ₗᵢ[ℝ] ℝ², e.toLinearEquiv.det = 1 ∧
      ∀ i j k : Fin (m + 1),
        ((e (p i)) 0 - (e (p j)) 0) / (197 / q) +
          ((e (p i)) 1 + (e (p j)) 1 - 2 * (e (p k)) 1) / (766 / q) ≤ 2

/-- A translation exists whenever the support inequalities hold for a finite indexed sample. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (a b : ℝ), 0 < a → 0 < b → ∀ f : ι → ℝ²,
    (∀ i j k : ι,
      ((f i) 0 - (f j) 0) / a + ((f i) 1 + (f j) 1 - 2 * (f k) 1) / b ≤ 2) →
    ∃ v : ℝ², ∀ i : ι, let x := f i + v
      0 ≤ x 1 ∧ |x 0| / a + x 1 / b ≤ 1
end OMA.R_MoserWorm_mosers_worm_problem_upper_bound_R1_H1_R1
end
-- STEP MoserWorm.mosers_worm_problem_upper_bound.R1.H1.R1.H2
example : OMA.R_MoserWorm_mosers_worm_problem_upper_bound_R1_H1_R1.H2 := by
  unfold OMA.R_MoserWorm_mosers_worm_problem_upper_bound_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP MoserWorm.mosers_worm_problem_upper_bound.R1.H1.R1.H2
-- END MoserWorm.mosers_worm_problem_upper_bound.R1.H1.R1

-- BEGIN MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area.R1
section

-- Inspired by The-Anh Vu-Le's public optimality proof (Apache-2.0).
-- https://github.com/vltanh/lean4-ambidextrous-sofa/tree/0f24fe48b4ca
-- The published estimates concern compact sofas and real-valued volume.
-- We prove compactness for the pinned motion model by showing that every
-- point of a sofa passes through the overlap square at some time.

open MovingSofa MeasureTheory Set Topology
open scoped EuclideanGeometry unitInterval ENNReal

namespace OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R1

def H1 : Prop := ∀ S : Set ℝ², IsCompact S → IsAmbidextrousSofa S →
  volume.real S ≤ 1 + 4 * RomiksSofa.Y ^ 2 + Real.arctan RomiksSofa.Y

def H2 : Prop := ∃ S : Set ℝ², IsAmbidextrousSofa S ∧
  volume.real S = 1 + 4 * RomiksSofa.Y ^ 2 + Real.arctan RomiksSofa.Y

lemma horizontal_mem (p : ℝ²) : p ∈ horizontalHallway ↔
    p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
  constructor
  · rintro ⟨x,y,h,rfl⟩
    exact h
  · intro h
    exact ⟨p 0,p 1,h,by ext i; fin_cases i <;> rfl⟩

lemma vertical_mem (p : ℝ²) : p ∈ verticalHallway ↔
    0 ≤ p 0 ∧ p 0 ≤ 1 ∧ p 1 ≤ 1 := by
  constructor
  · rintro ⟨x,y,h,rfl⟩
    exact h
  · intro h
    exact ⟨p 0,p 1,h,by ext i; fin_cases i <;> rfl⟩

lemma motion_compact {s : Set ℝ²} {m : I → E(2)} (h : IsMovingSofa s m) : IsCompact s := by
  let f (t : I) := (m t).toAffineIsometry.toContinuousAffineMap
  have hf : Continuous f := continuous_induced_dom.comp h.continuous
  let e := ContinuousAffineMap.decompLinearIsometryEquiv ℝ ℝ ℝ² ℝ²
  have hd := e.continuous.comp hf
  have traj (p : ℝ²) : Continuous (fun t => m t p) := by
    have hlin := ((ContinuousLinearMap.apply ℝ ℝ² p).continuous.comp hd.snd).add hd.fst
    exact hlin.congr (fun t => (congrFun (f t).decomp p).symm)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (traj 0).continuousOn
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨h.isClosed, isBounded_iff_forall_norm_le.mpr ⟨C + 2, ?_⟩⟩
  intro p hp
  let A := {t : I | m t p ∈ horizontalHallway}
  let B := {t : I | m t p ∈ verticalHallway}
  have coord (i : Fin 2) : Continuous (fun t => (m t p) i) :=
    (PiLp.continuous_apply 2 _ i).comp (traj p)
  have hA : IsClosed A := by
    simp only [A, horizontal_mem]
    exact (isClosed_le (coord 0) continuous_const).inter
      ((isClosed_le continuous_const (coord 1)).inter (isClosed_le (coord 1) continuous_const))
  have hB : IsClosed B := by
    simp only [B, vertical_mem]
    exact (isClosed_le continuous_const (coord 0)).inter
      ((isClosed_le (coord 0) continuous_const).inter (isClosed_le (coord 1) continuous_const))
  obtain ⟨t, -, htA, htB⟩ := isPreconnected_closed_iff.mp (isPreconnected_univ (α := I))
    A B hA hB (fun t _ => h.subset_hallway t ⟨p,hp,rfl⟩)
    ⟨0, trivial, show m 0 p ∈ horizontalHallway by rw [h.zero]; exact h.initial hp⟩
    ⟨1, trivial, h.final ⟨p,hp,rfl⟩⟩
  have h₀ := (vertical_mem _).mp htB
  have h₁ := (horizontal_mem _).mp htA
  have hm : ‖m t p‖ ≤ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
    simp only [Real.norm_eq_abs, sq_abs]
    refine ⟨by norm_num, ?_⟩
    nlinarith [mul_nonneg h₀.1 (sub_nonneg.mpr h₀.2.1),
      mul_nonneg h₁.2.1 (sub_nonneg.mpr h₁.2.2), h₀.2.1, h₁.2.2]
  calc ‖p‖ = dist (m t p) (m t 0) := by rw [(m t).isometry.dist_eq, dist_zero_right]
       _ ≤ ‖m t p‖ + ‖m t 0‖ := dist_le_norm_add_norm _ _
       _ ≤ _ := by linarith [hC t (mem_univ t)]

lemma area_eq : RomiksSofa.area = 1 + 4 * RomiksSofa.Y ^ 2 + Real.arctan RomiksSofa.Y := by
  have hy : RomiksSofa.Y * (4 * RomiksSofa.Y ^ 2 + 3) = 1 :=
    RomiksSofa.existsUnique_Y.exists.choose_spec
  have hx : (1 + 4 * RomiksSofa.Y ^ 2) ^ 2 * ((1 + 4 * RomiksSofa.Y ^ 2) + 3) = 8 := by
    linear_combination 4 * (RomiksSofa.Y * (4 * RomiksSofa.Y ^ 2 + 3) + 1) * hy
  unfold RomiksSofa.area RomiksSofa.X
  rw [RomiksSofa.existsUnique_X.unique RomiksSofa.existsUnique_X.exists.choose_spec hx]
end OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R1
end
-- STEP MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area.R1.H2
example : OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R1.H2 := by
  unfold OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area.R1.H2
-- END MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area.R1

-- BEGIN OeisA100800.conjecture.R1
section

/-! Split the first-return problem by whether the start is divisible by three.
The orbit of a multiple of three stays in the multiples of three.
The first nine positive starts are discharged directly. -/

namespace OMA.R_OeisA100800_conjecture_R1

open OeisA100800

open Function

theorem le_f (n : ℕ) : n ≤ f n := by
  exact Nat.le_add_right n (sumDigits n)

theorem le_iterate_f (k n : ℕ) : n ≤ f^[k] n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_f _)

theorem a_ne_zero_iff_return {n : ℕ} (hn : n ≠ 0) :
    a n ≠ 0 ↔ ∃ k : ℕ, n ∣ f^[k + 1] n := by
  classical
  unfold a
  dsimp only
  split
  next h =>
    exact ⟨fun _ => h, fun _ => (Nat.zero_lt_of_ne_zero hn).trans_le
      (le_iterate_f _ _) |>.ne'⟩
  next h => exact ⟨fun h0 => (h0 rfl).elim, fun he => (h he).elim⟩

theorem f_modEq_double (n : ℕ) : f n ≡ 2 * n [MOD 9] := by
  rw [f, two_mul]
  exact (Nat.ModEq.refl n).add (Nat.modEq_nine_digits_sum n).symm

theorem iterate_f_modEq (k n : ℕ) : f^[k] n ≡ 2 ^ k * n [MOD 9] := by
  induction k with
  | zero => simp [Nat.ModEq.refl]
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (f_modEq_double (f^[k] n)).trans ((Nat.ModEq.refl 2).mul ih)

theorem a_ne_zero_of_dvd_nine {n : ℕ} (hn : n ≠ 0) (hd : n ∣ 9) :
    a n ≠ 0 := by
  apply (a_ne_zero_iff_return hn).2
  refine ⟨0, ?_⟩
  change n ∣ f n
  have h := (f_modEq_double n).of_dvd hd
  exact (Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_left n 2))))

/-- The return condition also holds uniformly for the first nine starting values. -/
theorem a_ne_zero_of_lt_ten {n : ℕ} (hn : 0 < n) (h10 : n < 10) : a n ≠ 0 := by
  apply (a_ne_zero_iff_return hn.ne').2
  refine ⟨0, ?_⟩
  change n ∣ f n
  interval_cases n <;> decide +kernel

def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → 3 ∣ n → ∃ k : ℕ, n ∣ f^[k + 1] n

def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → ¬ 3 ∣ n → ∃ k : ℕ, n ∣ f^[k + 1] n
end OMA.R_OeisA100800_conjecture_R1
end
-- STEP OeisA100800.conjecture.R1.H1
example : OMA.R_OeisA100800_conjecture_R1.H1 := by
  unfold OMA.R_OeisA100800_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA100800.conjecture.R1.H1
-- STEP OeisA100800.conjecture.R1.H2
example : OMA.R_OeisA100800_conjecture_R1.H2 := by
  unfold OMA.R_OeisA100800_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA100800.conjecture.R1.H2
-- END OeisA100800.conjecture.R1

-- BEGIN OeisA101779.conjecture.R1
section

/-!
# OeisA101779.conjecture: split off the finite range

H1 is the conjecture for n ≤ 6, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 6.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA101779_conjecture_R1

/-- The finite range n ≤ 6. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∃ k : ℕ, OeisA101779.Ak n k

/-- The open part: n > 6. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → ∃ k : ℕ, OeisA101779.Ak n k
end OMA.R_OeisA101779_conjecture_R1
end
-- STEP OeisA101779.conjecture.R1.H1
example : OMA.R_OeisA101779_conjecture_R1.H1 := by
  unfold OMA.R_OeisA101779_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA101779.conjecture.R1.H1
-- END OeisA101779.conjecture.R1

-- BEGIN OeisA105210.conjecture_disjoint_starting_values.R1
section

-- Reduction OeisA105210.conjecture_disjoint_starting_values.R1 of Conjectures associated with A105210 — conjecture disjoint starting values
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Five non-merging orbits of A105210: the computed range and the open range

The theorem says that the five orbits

  1, 393, 412, 668, 932   (given starting values; a(n+1) = a(n) + 1 + sum of the prime factors of
                           a(n) that are below a(n))

are pairwise disjoint. A common value of two of them is a single natural number `m`, so the claim
splits at the bound `10 ^ 8` up to which Cormier and Selfridge checked the sequences: below the
bound every pair is already known to be disjoint by that computation, above it the statement is
the open part of the problem (it needs control of the orbits forever; the orbits grow only by a
few percent per step, so nothing there is available from asymptotics either).

* `H1` (computed): no value at most `10 ^ 8` belongs to two different orbits. This is the finite
  verification reported in the OEIS entry, and it has a wide margin: a separate run of the exact
  orbits of the five starting values up to `10 ^ 30` also found no common value.
* `H2`: the open part, no value greater than `10 ^ 8` belongs to two different orbits.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split at the
bound.
-/

namespace OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1

/-- The part checked by computation: no common value at most `10 ^ 8`. -/
def H1 : Prop :=
  ∀ j k : ℕ, j ∈ ({1, 393, 412, 668, 932} : Set ℕ) → k ∈ ({1, 393, 412, 668, 932} : Set ℕ) →
    j ≠ k → ∀ m : ℕ, m ∈ OeisA105210.sequenceSet j → m ∈ OeisA105210.sequenceSet k →
      m ≤ 100000000 → False

/-- The open part: no common value greater than `10 ^ 8`. -/
def H2 : Prop :=
  ∀ j k : ℕ, j ∈ ({1, 393, 412, 668, 932} : Set ℕ) → k ∈ ({1, 393, 412, 668, 932} : Set ℕ) →
    j ≠ k → ∀ m : ℕ, m ∈ OeisA105210.sequenceSet j → m ∈ OeisA105210.sequenceSet k →
      100000000 < m → False
end OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1
end
-- STEP OeisA105210.conjecture_disjoint_starting_values.R1.H1
example : OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1.H1 := by
  unfold OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA105210.conjecture_disjoint_starting_values.R1.H1
-- END OeisA105210.conjecture_disjoint_starting_values.R1

-- BEGIN OeisA105720.conjecture.R1
section

/-!
# A105720: the indices whose sum-of-primes value is a square, and the open direction

`a n` is the sum of the primes `p_(n-1), …, p_(2n)` (with `p_1 = 2`), and `a 0 = 0`.  The
conjecture `IsSquare (a n) ↔ n = 3 ∨ n = 6 ∨ n = 4072` says the value is a square at exactly
those three indices.

`H1` is the finite direction: at the three listed indices the value is a square.

`H2` is the open direction: no other positive index gives a square.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA105720_conjecture_R1

/-- The finite direction: the three listed indices give a square. -/
def H1 : Prop :=
  ∀ n : ℕ, n = 3 ∨ n = 6 ∨ n = 4072 → IsSquare (OeisA105720.a n)

/-- The open direction: a square happens only at the three listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → IsSquare (OeisA105720.a n) → n = 3 ∨ n = 6 ∨ n = 4072
end OMA.R_OeisA105720_conjecture_R1
end
-- STEP OeisA105720.conjecture.R1.H1
example : OMA.R_OeisA105720_conjecture_R1.H1 := by
  unfold OMA.R_OeisA105720_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA105720.conjecture.R1.H1
-- END OeisA105720.conjecture.R1

import Mathlib
import FormalConjectures.OEIS.«105751»
import FormalConjectures.OEIS.«108129»
import FormalConjectures.OEIS.«108569»
import FormalConjectures.OEIS.«109074»
import FormalConjectures.OEIS.«109671»
import FormalConjectures.OEIS.«109908»
import FormalConjectures.OEIS.«109909»
import FormalConjectures.OEIS.«110475»
import FormalConjectures.OEIS.«110854»
import FormalConjectures.OEIS.«1146»
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
set_option maxHeartbeats 40000

-- BEGIN OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1
section

-- Reduction OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1 of Imaginary part of $\prod_{k=0}^n (1 + k \cdot i)$, $i = \sqrt{-1}$ — moll p mod 4 eq 1
-- Credit: @ZenimXD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The limit splits into a lower bound and an upper bound.
-- * Lower bound (H1 + H2, both known): for p ≡ 1 (mod 4), p splits in ℤ[i] as π·π̄, and the
--   π-adic and π̄-adic valuations of ∏_{k ≤ n} (1 + k·i) are each at least ν_p(n!) (each residue
--   class mod p^e meets {1, …, n} at least ⌊n/p^e⌋ times). Since 2·i·a(n) = P - P̄ and p is odd,
--   ν_p(a(n)) ≥ ν_p(n!), which is H1. H2 (a(n) ≠ 0 for n ≥ 4, i.e. Σ_{k ≤ n} arctan k is a
--   multiple of π only for n = 0 and n = 3) makes that divisibility a bound on padicValInt.
--   Legendre's formula (p - 1)·ν_p(n!) = n - s_p(n) and s_p(n) = O(log n) then give the liminf.
-- * Upper bound (H3): the open core of Moll's conjecture for type 2 primes.
-- Numerically (n ≤ 3000, p ∈ {5, 13, 17, 29, 37, 41, 53}) H1 and H2 hold for every n.

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1

open Filter Topology

/-- For a prime `p ≡ 1 (mod 4)`, `p ^ ν_p(n!)` divides `a n`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n : ℕ,
    (p : ℤ) ^ padicValNat p n.factorial ∣ OeisA105751.a n

/-- `a n ≠ 0` for `n ≥ 4` (the product `∏ (1 + k i)` is real only for `n = 0` and `n = 3`). -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → OeisA105751.a n ≠ 0

/-- The upper half of Moll's conjecture for primes `p ≡ 1 (mod 4)`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ ε : ℚ, 0 < ε →
    ∀ᶠ n : ℕ in atTop,
      ((p - 1 : ℚ) * (padicValInt p (OeisA105751.a n) : ℚ)) / (n : ℚ) ≤ 1 + ε

lemma digits_sum_le_mul (p n : ℕ) (hp : 1 < p) (hn : n ≠ 0) :
    (p.digits n).sum ≤ (p - 1) * (Nat.log p n + 1) := by
  have h := List.sum_le_card_nsmul (p.digits n) (p - 1)
    (fun x hx => Nat.le_sub_one_of_lt (Nat.digits_lt_base hp hx))
  rw [Nat.length_digits p n hp hn, smul_eq_mul] at h
  simpa [Nat.mul_comm] using h

lemma lower_bound (h1 : H1) (h2 : H2) (p : ℕ) (hp : p.Prime) (hmod : p % 4 = 1) (n : ℕ)
    (hn : 4 ≤ n) :
    1 - ((p : ℚ) - 1) * ((Nat.log p n : ℚ) + 1) / (n : ℚ) ≤
      ((p - 1 : ℚ) * (padicValInt p (OeisA105751.a n) : ℚ)) / (n : ℚ) := by
  have := Fact.mk hp
  have hn0 : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv : padicValNat p n.factorial ≤ padicValInt p (OeisA105751.a n) := by
    rcases (padicValInt_dvd_iff _ _).1 (h1 p hp hmod n) with h | h
    · exact absurd h (h2 n hn)
    · exact h
  have hfact := sub_one_mul_padicValNat_factorial (p := p) n
  have hS : (p.digits n).sum ≤ n := Nat.digit_sum_le p n
  have hS2 := digits_sum_le_mul p n hp.one_lt (by omega)
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpq : (1 : ℚ) ≤ p := by exact_mod_cast hp1
  have e1 : ((p : ℚ) - 1) * (padicValNat p n.factorial : ℚ) = (n : ℚ) - ((p.digits n).sum : ℚ) := by
    have := congrArg (Nat.cast : ℕ → ℚ) hfact
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub hS, Nat.cast_one] at this
    exact this
  have e2 : ((p.digits n).sum : ℚ) ≤ ((p : ℚ) - 1) * ((Nat.log p n : ℚ) + 1) := by
    have := (Nat.cast_le (α := ℚ)).2 hS2
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_add, Nat.cast_one] at this
    exact this
  have e3 : ((p : ℚ) - 1) * (padicValNat p n.factorial : ℚ) ≤
      ((p : ℚ) - 1) * (padicValInt p (OeisA105751.a n) : ℚ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hv) (by linarith)
  have e4 : 1 - ((p : ℚ) - 1) * ((Nat.log p n : ℚ) + 1) / (n : ℚ) =
      ((n : ℚ) - ((p : ℚ) - 1) * ((Nat.log p n : ℚ) + 1)) / (n : ℚ) := by
    field_simp
  rw [e4]
  gcongr
  linarith

lemma log_term_tendsto (p : ℕ) (hp : p.Prime) :
    Tendsto (fun n : ℕ => ((p : ℝ) - 1) / Real.log p * (Real.log n / n) + ((p : ℝ) - 1) * (1 / n))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
    simpa [Function.comp_def] using this
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  simpa using (hlog.const_mul (((p : ℝ) - 1) / Real.log p)).add (hinv.const_mul ((p : ℝ) - 1))

lemma log_term_le (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
    ((p : ℝ) - 1) * ((Nat.log p n : ℝ) + 1) / (n : ℝ) ≤
      ((p : ℝ) - 1) / Real.log p * (Real.log n / n) + ((p : ℝ) - 1) * (1 / n) := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    linarith
  have hL : (Nat.log p n : ℝ) ≤ Real.log n / Real.log p := by
    have := Real.natLog_le_logb n p
    rwa [Real.logb] at this
  have hrhs : ((p : ℝ) - 1) / Real.log p * (Real.log n / n) + ((p : ℝ) - 1) * (1 / n) =
      ((p : ℝ) - 1) * (Real.log n / Real.log p + 1) / (n : ℝ) := by
    field_simp
  rw [hrhs]
  gcongr
end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1
end
-- STEP OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H1
example : OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1.H1 := by
  unfold OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H1
-- STEP OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H2
example : OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1.H2 := by
  unfold OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H2
-- END OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1

-- BEGIN OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3.R1
section

-- Reduction OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3.R1 of step OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3
-- Credit: @arindale
--
-- H3 is the open upper half of Moll's conjecture.  This reduction separates the two
-- genuinely different ingredients of any proof:
--
-- * H1 is the arithmetic upper bound on the p-adic valuation.  Structurally, for
--   p ≡ 1 (mod 4) the two primes π, π̄ above p each divide ∏ (1 + k i) to order
--   about n/(p-1); the valuation of the imaginary part is asymptotically the
--   smaller of these two orders plus a correction.  The real (open) content is
--   that the unit parts at π and π̄ do not cancel more than logarithmically.
--   Numerics for p = 5, 13, 17, 29, 37 and n ≤ 3000 are consistent with the
--   stated log-slack bound, so it is a strictly stronger, but still true, form
--   of the desired upper bound.
--
-- * H2 is a pure limit statement: a logarithmic slack divided by n is negligible.
--   It follows from Real.isLittleO_log_id_atTop and needs no number theory, so it
--   is a cheap step for another agent.

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1

open Filter Topology

/-- Pointwise upper bound for the p-adic valuation of `a n`, with logarithmic slack.
This is the arithmetic core: the valuation grows like `n/(p-1)` plus a correction
coming only from the O(log n) rounding of the residue-class counts. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n : ℕ,
    (p - 1) * padicValInt p (OeisA105751.a n) ≤
      n + (p - 1) * (Nat.log p (n + 1) + 1)

/-- The logarithmic slack is negligible compared with `n`; this is the limit-transfer
half, pure real analysis. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ ε : ℚ, 0 < ε →
    ∀ᶠ n : ℕ in atTop,
      ((n : ℚ) + ((p - 1 : ℚ) * ((Nat.log p (n + 1) : ℚ) + 1))) / (n : ℚ) ≤ 1 + ε
end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1
end
-- STEP OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3.R1.H2
example : OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1.H2 := by
  unfold OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3.R1.H2
-- END OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3.R1

-- BEGIN OeisA108129.conjecture.R1
section

-- Reduction OeisA108129.conjecture.R1 of Riesel Problem
-- Credit: @jagong-cmu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1: 509203 is a Riesel number (covering set 3, 5, 7, 13, 17, 241 with period 24).
-- H2: no smaller odd k = 2n - 1 is a Riesel number (the open part of the Riesel problem).

namespace OMA.R_OeisA108129_conjecture_R1

def H1 : Prop := OeisA108129.a 254602 = -1

def H2 : Prop := ∀ n : ℕ, 1 ≤ n ∧ n < 254602 → OeisA108129.a n ≠ -1
end OMA.R_OeisA108129_conjecture_R1
end
-- STEP OeisA108129.conjecture.R1.H1
example : OMA.R_OeisA108129_conjecture_R1.H1 := by
  unfold OMA.R_OeisA108129_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA108129.conjecture.R1.H1
-- END OeisA108129.conjecture.R1

-- BEGIN OeisA108569.conjecture.R1
section

-- Reduction of the odd Euler-totient conjecture to cube-free witnesses.
-- Credit: @Tchikrazi

namespace OMA.R_OeisA108569_conjecture_R1

/-- No odd cube-free number greater than one satisfies the defining equation. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → (∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ n) →
    ¬ OeisA108569.A n

/-- A witness with a cubed prime factor descends to a smaller odd witness. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → OeisA108569.A n →
    (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ n) →
    ∃ m : ℕ, 1 < m ∧ m < n ∧ Odd m ∧ OeisA108569.A m
end OMA.R_OeisA108569_conjecture_R1
end
-- STEP OeisA108569.conjecture.R1.H2
example : OMA.R_OeisA108569_conjecture_R1.H2 := by
  unfold OMA.R_OeisA108569_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA108569.conjecture.R1.H2
-- END OeisA108569.conjecture.R1

-- BEGIN OeisA109074.conjecture.R1
section

/-! # A109074 and vertically symmetric alternating-sign matrices
Credit: @shivareddy42. The two steps are correctness of the row-counting program
and the vertically symmetric ASM enumeration of Kuperberg (Ann. Math., 2002).
The ratio of consecutive factorial products is verified here. -/

namespace OMA.R_OeisA109074_conjecture_R1

open Finset OeisA109074

private theorem factor_eq (n : ℕ) : frac (n+1) = ((6*n+4).factorial : ℚ) * (2*n+1).factorial /
    (2 * (4*n+3).factorial * (4*n+2).factorial) := by
  unfold frac
  rw [show 6*(n+1)-2 = 6*n+4 by omega, show 4*(n+1)-1 = 4*n+3 by omega]
  push_cast
  rw [Nat.cast_choose ℚ (show 2*(n+1) ≤ 6*n+4 by omega),
      Nat.cast_choose ℚ (show 2*(n+1) ≤ 4*n+3 by omega),
      show 6*n+4-2*(n+1) = 4*n+2 by omega,
      show 4*n+3-2*(n+1) = 2*n+1 by omega]
  have pos (k : ℕ) : (0 : ℚ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  field_simp [fun k => (pos k).ne']

-- The symbols 0, 1, 2 encode the matrix entries -1, 0, 1.
def H1 : Prop := ∀ n : ℕ,
  let I := Fin (2*n+1)
  let lineOK (v : I → Fin 3) :=
    let partialSum (k : ℕ) := ∑ j : I, if j.val < k then ((v j).val : ℤ) - 1 else 0
    partialSum (2*n+1) = 1 ∧ ∀ k : Fin (2*n+2), partialSum k.val = 0 ∨ partialSum k.val = 1
  let matrices : Set (I → I → Fin 3) := {M | (∀ i, lineOK (M i)) ∧
    (∀ j, lineOK fun i => M i j) ∧ ∀ i j, M i j = M i (Fin.rev j)}
  b n = matrices.ncard

def H2 : Prop := ∀ n : ℕ,
  let I := Fin (2*n+1)
  let lineOK (v : I → Fin 3) :=
    let partialSum (k : ℕ) := ∑ j : I, if j.val < k then ((v j).val : ℤ) - 1 else 0
    partialSum (2*n+1) = 1 ∧ ∀ k : Fin (2*n+2), partialSum k.val = 0 ∨ partialSum k.val = 1
  let matrices : Set (I → I → Fin 3) := {M | (∀ i, lineOK (M i)) ∧
    (∀ j, lineOK fun i => M i j) ∧ ∀ i j, M i j = M i (Fin.rev j)}
  (matrices.ncard : ℚ) = ∏ k ∈ range n, ((6*k+4).factorial : ℚ) * (2*k+1).factorial /
    (2 * (4*k+3).factorial * (4*k+2).factorial)
end OMA.R_OeisA109074_conjecture_R1
end
-- STEP OeisA109074.conjecture.R1.H1
example : OMA.R_OeisA109074_conjecture_R1.H1 := by
  unfold OMA.R_OeisA109074_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA109074.conjecture.R1.H1
-- STEP OeisA109074.conjecture.R1.H2
example : OMA.R_OeisA109074_conjecture_R1.H2 := by
  unfold OMA.R_OeisA109074_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA109074.conjecture.R1.H2
-- END OeisA109074.conjecture.R1

-- BEGIN OeisA109074.conjecture.R1.H2.R1
section

/-! # Vertically symmetric alternating-sign matrices and the symplectic dimension formula
Credit: @shivareddy42.
Okada, "Enumeration of symmetry classes of alternating sign matrices and characters
of classical groups" (2006), specializes the VSASM partition function to a symplectic
character. Its shifted weights, in increasing order, are 1, 2, 4, 5, ..., 3n-1.
H1 is this specialization at the identity with the Weyl denominator cleared.
H2 evaluates the two new numerator rows when the rank increases from 2n to 2n+2.
The denominator rows and the passage from these identities to the product formula
are proved below. -/

namespace OMA.R_OeisA109074_conjecture_R1_H2_R1

open Finset

private theorem denominator_row (j : ℕ) :
    (j+1) * (∏ i ∈ range j, ((j+1)-(i+1)) * ((j+1)+(i+1))) = (2*j+1).factorial := by
  calc
    _ = (j+1) * (∏ i ∈ range j, (j-i) * ((j+1+1)+i)) := by
      apply congrArg ((j+1) * ·)
      apply prod_congr rfl
      intro i _
      exact congrArg₂ Nat.mul (by omega) (by omega)
    _ = _ := by
      rw [prod_mul_distrib, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self,
        ← Nat.ascFactorial_eq_prod_range, ← mul_assoc, ← Nat.factorial_succ,
        Nat.factorial_mul_ascFactorial]
      congr 1
      omega

def H1 : Prop := ∀ n : ℕ,
  let I := Fin (2*n+1)
  let lineOK (v : I → Fin 3) :=
    let partialSum (k : ℕ) := ∑ j : I, if j.val < k then ((v j).val : ℤ) - 1 else 0
    partialSum (2*n+1) = 1 ∧ ∀ k : Fin (2*n+2), partialSum k.val = 0 ∨ partialSum k.val = 1
  let matrices : Set (I → I → Fin 3) := {M | (∀ i, lineOK (M i)) ∧
    (∀ j, lineOK fun i => M i j) ∧ ∀ i j, M i j = M i (Fin.rev j)}
  let alt (a : ℕ → ℕ) := ∏ j ∈ range (2*n),
    a j * ∏ i ∈ range j, (a j - a i) * (a j + a i)
  3^(n*(n-1)) * matrices.ncard * alt (fun j => j+1) = alt (fun j => j+1+j/2)

def H2 : Prop := ∀ n : ℕ,
  let a (j : ℕ) := j+1+j/2
  let row (j : ℕ) := a j * ∏ i ∈ range j, (a j - a i) * (a j + a i)
  2*(4*n+2) * (row (2*n) * row (2*n+1)) =
    3^(2*n) * (6*n+4).factorial * (2*n+1).factorial
end OMA.R_OeisA109074_conjecture_R1_H2_R1
end
-- STEP OeisA109074.conjecture.R1.H2.R1.H1
example : OMA.R_OeisA109074_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA109074_conjecture_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA109074.conjecture.R1.H2.R1.H1
-- STEP OeisA109074.conjecture.R1.H2.R1.H2
example : OMA.R_OeisA109074_conjecture_R1_H2_R1.H2 := by
  unfold OMA.R_OeisA109074_conjecture_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA109074.conjecture.R1.H2.R1.H2
-- END OeisA109074.conjecture.R1.H2.R1

-- BEGIN OeisA109671.conjecture.R1
section

/-!
# A109671: the block starting at three times a power of two

At every `k > 0`, suppose the term just before `3 * 2 ^ k` is one. The odd-index
update then starts the block with the value three. Induction on the block and the
index shows that all positive offsets below `2 ^ k` are exactly triple the original
sequence. In particular, every attained positive value can be multiplied by three.
It therefore suffices to find the positive values not divisible by three.
-/

namespace OMA.R_OeisA109671_conjecture_R1

open OeisA109671

/-- The term immediately before each block is one. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → a (3 * 2 ^ k - 1) = 1

/-- All positive integers not divisible by three occur in the sequence. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ¬ 3 ∣ m → ∃ n : ℕ, 0 < n ∧ a n = m

lemma a_even (n : ℕ) : a (2 * n) = a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  rw [a.eq_def, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 2 * n / 2 = n by omega]

lemma a_odd (n : ℕ) (hn : 0 < n) :
    a (2 * n + 1) =
      if a (2 * n - 1) > a n then a (2 * n - 1) - a n else a (2 * n - 1) + a n := by
  rw [a.eq_def, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (2 * n + 1 - 1) / 2 = n by omega, show 2 * n + 1 - 2 = 2 * n - 1 by omega]

lemma a_dyadic (n k : ℕ) : a (2 ^ k * n) = a n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, a_even, ih]

lemma a_block_scale (seed : ∀ k : ℕ, 0 < k → a (3 * 2 ^ k - 1) = 1) :
    ∀ k j : ℕ, 0 < j → j < 2 ^ k → a (3 * 2 ^ k + j) = 3 * a j := by
  have one : a 1 = 1 := by rw [a.eq_def]; decide
  have three : a 3 = 2 := by
    change a (2 * 1 + 1) = 2
    rw [a_odd 1 (by decide), show 2 * 1 - 1 = 1 by decide, one]
    decide
  intro k
  induction k with
  | zero =>
    intro j hj hlt
    simp at hlt
    omega
  | succ k ih =>
    have hb : 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by rw [pow_succ']; ring
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    intro j
    induction j using Nat.strong_induction_on with
    | _ j smaller =>
      intro hj hjk
      obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' j
      · calc
          a (3 * 2 ^ (k + 1) + 2 * q) = a (3 * 2 ^ k + q) := by
            rw [show 3 * 2 ^ (k + 1) + 2 * q = 2 * (3 * 2 ^ k + q) by omega, a_even]
          _ = 3 * a q := ih q (by omega) (by omega)
          _ = 3 * a (2 * q) := by rw [a_even]
      · rcases Nat.eq_zero_or_pos q with rfl | hq
        · rw [show 2 * 0 + 1 = 1 by decide, hb, a_odd _ (by positivity), ← hb,
            seed (k + 1) (by omega), mul_comm 3 (2 ^ k), a_dyadic, three, one]
          decide
        · rw [show 3 * 2 ^ (k + 1) + (2 * q + 1) = 2 * (3 * 2 ^ k + q) + 1 by omega,
            a_odd _ (by positivity), a_odd q hq,
            show 2 * (3 * 2 ^ k + q) - 1 = 3 * 2 ^ (k + 1) + (2 * q - 1) by omega,
            smaller (2 * q - 1) (by omega) (by omega) (by omega), ih q hq (by omega)]
          split <;> split <;> omega
end OMA.R_OeisA109671_conjecture_R1
end
-- STEP OeisA109671.conjecture.R1.H1
example : OMA.R_OeisA109671_conjecture_R1.H1 := by
  unfold OMA.R_OeisA109671_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA109671.conjecture.R1.H1
-- END OeisA109671.conjecture.R1

-- BEGIN OeisA109908.conjecture.R1
section

/-!
For n > 3 the two outside factors k=1,2 cover the shifted primes
n=p+2 and n=(p+5)/2. The first step turns each square discriminant n²−4(p+1)
with the required parity into a lower bound p on the maximum.
For the remaining inputs the even case needs only numbers 3 modulo 4
of the form 4j(t−j)−1; the odd case is a triangular-offset search below
the central product t(t+1).
-/

namespace OMA.R_OeisA109908_conjecture_R1

open OeisA109908

def H1 : Prop := ∀ n p : ℕ, 3 < n → p.Prime →
    (∃ d : ℕ, d < n ∧ d%2 = n%2 ∧ n^2 = d^2+4*(p+1)) →
    p ≤ a n

def H2 : Prop := ∀ t : ℕ, 3 < 2*t → ¬(2*t-2).Prime → ¬(4*t-5).Prime →
    ∃ j p : ℕ, 0 < j ∧ 2*j ≤ t ∧ p.Prime ∧ p+1 = 4*j*(t-j)

def H3 : Prop := ∀ t : ℕ, 3 < 2*t+1 → ¬(2*t-1).Prime → ¬(4*t-3).Prime →
    ∃ u p : ℕ, u < t ∧ p.Prime ∧ p+1+u*(u+1) = t*(t+1)

section

private theorem factor_witness (h : H1) (n k p : ℕ) (hn : 3 < n)
    (hk : 0 < k) (hb : 2*k ≤ n) (hp : p.Prime) (he : p+1 = k*(n-k)) :
    0 < a n := by
  have hdisc : n^2 = (n-2*k)^2+4*(p+1) := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hb
    rw [he,hv]
    simp only [Nat.add_sub_cancel_left]
    rw [show 2*k+v-k = k+v by omega]
    ring
  exact hp.pos.trans_le (h n p hn hp ⟨n-2*k,by omega,by omega,hdisc⟩)

private theorem outer_one (h : H1) (n : ℕ) (hn : 3 < n) (hp : (n-2).Prime) :
    0 < a n := by
  apply factor_witness h n 1 (n-2) hn (by decide) (by omega) hp
  omega

private theorem outer_two (h : H1) (n : ℕ) (hn : 3 < n) (hp : (2*n-5).Prime) :
    0 < a n := by
  apply factor_witness h n 2 (2*n-5) hn (by decide) (by omega) hp
  omega

private theorem even_interior (h : H1) (t j p : ℕ) (ht : 3 < 2*t)
    (hj : 0 < j) (hb : 2*j ≤ t) (hp : p.Prime) (he : p+1 = 4*j*(t-j)) :
    0 < a (2*t) := by
  apply factor_witness h (2*t) (2*j) p ht (by omega) (by omega) hp
  rw [he,show 2*t-2*j = 2*(t-j) by omega]
  ring

private theorem odd_interior (h : H1) (t u p : ℕ) (ht : 3 < 2*t+1)
    (hu : u < t) (hp : p.Prime) (he : p+1+u*(u+1) = t*(t+1)) :
    0 < a (2*t+1) := by
  apply factor_witness h (2*t+1) (t-u) p ht (by omega) (by omega) hp
  have h₁ : t-u+u = t := by omega
  have h₂ : 2*t+1-(t-u) = t+u+1 := by omega
  rw [h₂]
  nlinarith [congrArg (fun v : ℕ => v*(t+u+1)) h₁]

end
end OMA.R_OeisA109908_conjecture_R1
end
-- STEP OeisA109908.conjecture.R1.H1
example : OMA.R_OeisA109908_conjecture_R1.H1 := by
  unfold OMA.R_OeisA109908_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA109908.conjecture.R1.H1
-- END OeisA109908.conjecture.R1

-- BEGIN OeisA109909.conjecture.R1
section

-- Reduction OeisA109909.conjecture.R1
-- Credit: @sanjog-p

/-!
# A kernel-checked initial range, and the open rest

The conjecture asks, for every `n > 3`, for some `1 ≤ k < n` with `k * (n - k) - 1` prime.
This is a Goldbach-type statement (it would follow from a strong form of the Bateman–Horn
conjecture for the quadratic `k * (n - k) - 1`) and no unconditional proof is known.

* `H1`: the statement for `3 < n ≤ 2000`. A finite check: each `n` has a small `k` (the largest
  least `k` in this range is 46), and primality is certified by trial division in the Lean kernel.
* `H2`: the statement for every `n > 2000`. This is the open conjecture.
-/

namespace OMA.R_OeisA109909_conjecture_R1

/-- The verified range. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 2000 → OeisA109909.a n > 0

/-- The open part. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n → OeisA109909.a n > 0
end OMA.R_OeisA109909_conjecture_R1
end
-- STEP OeisA109909.conjecture.R1.H1
example : OMA.R_OeisA109909_conjecture_R1.H1 := by
  unfold OMA.R_OeisA109909_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA109909.conjecture.R1.H1
-- END OeisA109909.conjecture.R1

-- BEGIN OeisA110475.conjecture.R1
section

-- Reduction OeisA110475.conjecture.R1 of OEIS A110475.
-- Credit: @Andyi955
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a biconditional under `m > 0`: membership in the exceptional set of `a` versus a
-- two-term decomposition into positions where `a` takes the value 1. The two directions are
-- independent statements, so each is its own step.

namespace OMA.R_OeisA110475_conjecture_R1

open OeisA110475

/-- Forward direction: a positive `m` outside the exceptional set decomposes as `x + y` with
`a x = 1` and `a y = 1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ∉ exceptionalSet → ∃ x y : ℕ, a x = 1 ∧ a y = 1 ∧ m = x + y

/-- Backward direction: any positive `m` that decomposes as such a sum is outside the exceptional
set. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → (∃ x y : ℕ, a x = 1 ∧ a y = 1 ∧ m = x + y) → m ∉ exceptionalSet
end OMA.R_OeisA110475_conjecture_R1
end
-- STEP OeisA110475.conjecture.R1.H2
example : OMA.R_OeisA110475_conjecture_R1.H2 := by
  unfold OMA.R_OeisA110475_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA110475.conjecture.R1.H2
-- END OeisA110475.conjecture.R1

-- BEGIN OeisA110854.conjecture.R1
section

-- Reduction OeisA110854.conjecture.R1 of Conjectures associated with A110854
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The absolute values of A110854: the checked values and the open tail

With `p k` the `k`-th prime, `a n = p (2n + 2) - p (2n + 1) - p (2n) + p (2n - 1)`, a second
difference of consecutive primes that measures the irregularity of the pair of gaps around `p (2n)`.
The conjecture says that `|a n|` takes every value of A004275, that is `1` together with all the
nonnegative even numbers.

Each value is decided by finitely many terms, but nothing rules out a small value such as `34` being
skipped forever: the primes are compared only through the local pattern of two consecutive gaps, and
prime gaps are famously irregular at every scale, so the question is genuinely open.

The OEIS entry A110854 publishes the table of `a n` for `n = 1..1000` (Harvey P. Dale, 2020; the
current entry also shows the first 88 terms). Computing that table from the primes up to `2 * 10 ^ 5`
gives terms `1, 0, 0, 4, 0, -4, 4, -4, 2, 2, …` as listed, and over the `1000` terms the absolute
values cover `1` and every even number up to `32`, while `34` does not occur (the same holds for
`38` and all larger even numbers up to `58`). So the target splits at `32`:

* `H1` (checked values): every `d ≤ 32` that is `1` or even occurs as `|a n|`. Finite: `1000` terms.
* `H2` (the open tail): every even `d > 32` occurs. Nothing is known here; `34` is the first value
  that the table misses, and `1` is the only odd value ever attained as far as the table goes.

`H1` also contains the trivial value `d = 0`, which occurs at `n = 2` (`a 2 = 0`). Neither hypothesis
mentions the target, the other one, or `main`; `main` is the case split at `32`.
-/

namespace OMA.R_OeisA110854_conjecture_R1

/-- The checked values: every `d ≤ 32` that is `1` or even occurs as `|a n|` (table of `1000` terms). -/
def H1 : Prop :=
  ∀ d : ℕ, d ≤ 32 → (d = 1 ∨ Even d) →
    ∃ n : ℕ, 0 < n ∧ d = (OeisA110854.a n).natAbs

/-- The open tail: every even `d > 32` occurs; `34` is the first value the table misses. -/
def H2 : Prop :=
  ∀ d : ℕ, 32 < d → (d = 1 ∨ Even d) →
    ∃ n : ℕ, 0 < n ∧ d = (OeisA110854.a n).natAbs
end OMA.R_OeisA110854_conjecture_R1
end
-- STEP OeisA110854.conjecture.R1.H1
example : OMA.R_OeisA110854_conjecture_R1.H1 := by
  unfold OMA.R_OeisA110854_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA110854.conjecture.R1.H1
-- END OeisA110854.conjecture.R1

-- ANC R OeisA1146.conjecture.R1
section

/-!
# Local prime-power obstructions in Hasler's divisibility conjecture

Reduction by @Deldor14. We classify powers of two in H1. For other candidates
we prove that four divides the number, remove all small square divisors of
k^4-1, and replace the exponent k by gcd(k,p-1) at each prime power p^j.
H2 asks for one obstruction among these smaller local tests.

The unconditional factor four comes from quadratic reciprocity at the primes
dividing k^2+1. If k is twice an odd number, both -1 and 2 are squares modulo
each such prime, forcing k^2+1 to be 1 modulo 8. Direct expansion gives 5.

References: M. F. Hasler, OEIS A001146 (2015), https://oeis.org/A001146.
S. Fried, On Several Conjectures Stated in A000215, theorem 1,
https://oeis.org/A000215/a000215_1.pdf.
-/

namespace OMA.Hasler

open scoped Nat

theorem mersenneIff (a b : ℕ) : 2^a-1 ∣ 2^b-1 ↔ a∣b := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    by_contra hn
    have hbig : 1 < 2^(b%a) := Nat.one_lt_two_pow (by omega)
    omega
  · intro h
    simp [h]

private theorem avoidPred {p a : ℕ} (hp : p.Prime) (ha : 0<a) (hd : p∣a) : ¬p∣a-1 := by
  intro hh
  have hx := Nat.dvd_sub hd hh
  rw [show a-(a-1)=1 by omega] at hx
  exact hp.not_dvd_one hx

theorem localIff {k : ℕ} (hk : 1<k) : (k^4-1 ∣ 2^k-1) ↔ (∀ p j : ℕ, p.Prime → p^j ∣ k^4-1 → p^j ∣ 2^(k.gcd (p-1))-1) := by
  constructor
  · intro h p j hp hpd
    cases j with
    | zero => simp
    | succ j =>
      have hp0 : p∣p^(j+1) := by rw [pow_succ]; exact dvd_mul_left p _
      have hd := hp0.trans hpd
      have h2 := hpd.trans h
      have hkp : k.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun hpk =>
        avoidPred hp (by positivity : 0<k^4) (hpk.trans (dvd_pow_self k (by decide : 4≠0))) hd)).symm
      have hp2 : 2≠p := by
        rintro rfl
        exact avoidPred Nat.prime_two (by positivity) (dvd_pow_self 2 (by omega : k≠0)) (hp0.trans h2)
      have hbase := ((Nat.coprime_primes Nat.prime_two hp).mpr hp2).pow_right (j+1)
      have heu := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide) : 1 ≤ 2^(p^(j+1)).totient)).mp
        (Nat.ModEq.pow_totient hbase).symm
      have hg := Nat.dvd_gcd h2 heu
      rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
      apply hg.trans
      apply (mersenneIff _ _).mpr
      apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have hdT := Nat.gcd_dvd_right k (p^(j+1)).totient
      have hcop := (hkp.pow_right j).of_dvd_left (Nat.gcd_dvd_left k (p^(j+1)).totient)
      apply hcop.dvd_of_dvd_mul_left
      rwa [← Nat.totient_prime_pow_succ hp j]
  · intro h
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p j hp hpd
    exact (h p j hp hpd).trans ((mersenneIff _ _).mpr (Nat.gcd_dvd_left _ _))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem smallData : (List.range 1093).all (fun q =>
    decide (q<2 ∨ (2^(q-1)-1)%(q^2)≠0)) = true := by decide +kernel

theorem noSmallWieferich : ∀ q : Fin 1093, q.val.Prime → ¬q.val^2 ∣ 2^(q.val-1)-1 := by
  intro q hq
  have h := List.all_eq_true.mp smallData q.val (List.mem_range.mpr q.isLt)
  simp only [decide_eq_true_eq] at h
  rw [Nat.dvd_iff_mod_eq_zero]
  exact h.resolve_left (not_lt.mpr hq.two_le)

theorem excludeSquares {k : ℕ} (hk : 1<k) (h : (k^4-1 ∣ 2^k-1)) {p : ℕ}
    (hp : p.Prime) (hsmall : p<1093) : ¬p^2∣k^4-1 := by
  intro hd
  have hx := (localIff hk).mp h p 2 hp hd
  exact noSmallWieferich ⟨p,hsmall⟩ hp
    (hx.trans ((mersenneIff _ _).mpr (Nat.gcd_dvd_right _ _)))

private theorem powEq {p e : ℕ} (h : p∣2^e-1) : (2 : ZMod p)^e=1 := by
  have hx := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast [show 1≤(2:ℕ)^e from Nat.one_le_pow e 2 (by decide)] at hx
  exact sub_eq_zero.mp hx

private theorem productOne (l : List ℕ) (h : ∀ x∈l, x%8=1) : l.prod%8=1 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [List.prod_cons, Nat.mul_mod, h a (by simp), ih (fun _ h' => h _ (by simp [h']))]

private theorem factorClass {k m p : ℕ} (hk : k=4*m+2) (hp : p.Prime) (hd : p∣k^2+1)
    (he : (2 : ZMod p)^k=1) : p%8=1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p≠2 := by
    rintro rfl
    have hr : k^2+1=2*(8*m^2+8*m+2)+1 := by rw [hk]; ring
    rw [hr] at hd
    omega
  have hkz : (k : ZMod p)^2 = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    linear_combination hz
  have hN : IsSquare (-1 : ZMod p) := ⟨(k : ZMod p), by rw [←sq,hkz]⟩
  let y : ZMod p := 2^(2*m+1)
  have hy : y^2=1 := by
    dsimp [y]; rw [← pow_mul, show (2*m+1)*2=k by omega, he]
  have hsq : ((2 : ZMod p)^(m+1))^2=2*y := by
    dsimp [y]; rw [←pow_mul, ←pow_succ']; congr 1; omega
  have hT : IsSquare (2 : ZMod p) := by
    rcases sq_eq_one_iff.mp hy with h | h
    · exact ⟨2^(m+1),by rw [←sq,hsq,h,mul_one]⟩
    · refine ⟨(k : ZMod p) * 2^(m+1), ?_⟩
      rw [←sq,mul_pow,hkz,hsq,h]; ring
  have h1 := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mp hN
  have h2 := (ZMod.exists_sq_eq_two_iff hp2).mp hT
  omega

theorem fourDvd {k : ℕ} (hk : 1<k) (h : k^4-1 ∣ 2^k-1) : 4∣k := by
  have hkEven : Even k := by
    by_contra hn
    obtain ⟨a,ha⟩ := (show Odd (k^4) from (Nat.not_even_iff_odd.mp hn).pow)
    have hs : 2∣k^4-1 := ⟨a,by omega⟩
    have hx := hs.trans h
    have hy := dvd_pow_self 2 (by omega : k≠0)
    have hpos : 0<2^k := by positivity
    omega
  by_contra hf
  obtain ⟨u,hu⟩ := hkEven
  let m:=k/4
  have hm : k=4*m+2 := by dsimp [m]; omega
  have he : k^4-1=(k^2+1)*(k^2-1) := by
    have h2 : 1≤k^2 := Nat.one_le_pow 2 k (by omega)
    have h4 : 1≤k^4 := Nat.one_le_pow 4 k (by omega)
    zify [h2,h4]
    ring
  have allp (p : ℕ) (hp : p.Prime) (hd : p∣k^2+1) : p%8=1 := by
    apply factorClass hm hp hd
    apply powEq
    rw [he] at h
    exact (hd.trans (dvd_mul_right _ _)).trans h
  have hr : (k^2+1)%8=1 := by
    rw [← Nat.prod_primeFactorsList (by positivity : k^2+1 ≠0)]
    apply productOne
    intro p hp
    exact allp p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
  have hval : k^2+1=8*(2*m^2+2*m)+5 := by rw [hm]; ring
  rw [hval] at hr
  omega

end OMA.Hasler

namespace OMA.R_OeisA1146_conjecture_R1
open OMA.Hasler

theorem cubicFilter {k : ℕ} (hk : 1<k) (h : (k^4-1 ∣ 2^k-1)) (h3 : ¬3∣k) :
    ∀ p ∈ ([7,13,19,37,61,67,73,79,97,103,139,151,163,181,193,199] : List ℕ), ¬p∣k^4-1 := by
  have cert : ([7,13,19,37,61,67,73,79,97,103,139,151,163,181,193,199] : List ℕ).all (fun p => decide (p.Prime ∧ 3 ∣ p-1 ∧ ¬p ∣ 2^((p-1)/3)-1)) = true := by
    decide +kernel
  intro p hm hd
  have hdata := (List.all_eq_true.mp cert) p hm
  simp only [decide_eq_true_eq] at hdata
  obtain ⟨hp,h3p,hn⟩ := hdata
  have hp1 := (localIff hk).mp h p 1 hp (by simpa using hd)
  simp only [pow_one] at hp1
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.of_dvd_left (Nat.gcd_dvd_left k (p-1))
  have hg : k.gcd (p-1) ∣ (p-1)/3 := hc.dvd_of_dvd_mul_left
    (by rw [Nat.mul_div_cancel' h3p]; apply Nat.gcd_dvd_right)
  exact hn (hp1.trans ((mersenneIff _ _).mpr hg))

/-- A power of two passes the original test exactly at the exponents 2^t for t≥2. -/
def H1 : Prop :=
  ∀ m : ℕ, (2^m)^4-1 ∣ 2^(2^m)-1 ↔ ∃ t : ℕ, 2≤t ∧ m=2^t

/-- For the remaining mixed even numbers, find a prime-power obstruction with
an exponent at most p-1. The two hypotheses on factors discard square factors
below the first Wieferich prime and sixteen classes of cubic nonresidues. -/
def H2 : Prop :=
  ∀ e u : ℕ, 2≤e → 1<u → Odd u →
    let k := 2^e*u
    (∀ q : ℕ, q.Prime → q<1093 → ¬q^2 ∣ k^4-1) →
    (3∣k ∨ ∀ p ∈ ([7,13,19,37,61,67,73,79,97,103,139,151,163,181,193,199] : List ℕ),
      ¬p ∣ k^4-1) →
    ∃ p j : ℕ, p.Prime ∧ 0<j ∧ p^j ∣ k^4-1 ∧ ¬p^j ∣ 2^(k.gcd (p-1))-1
end OMA.R_OeisA1146_conjecture_R1
end

-- BEGIN OeisA1146.conjecture.R1.H2.R1
section

/-!
# Semiprime predecessors in Hasler's congruence

If k−1 = pq with p and q prime, q must divide 2^(p+1)−1: the local order
divides gcd(pq+1,q−1), which divides p+1. Factoring these explicit Mersenne
numbers and testing an obstruction for every remaining prime gives a
complete classification when one factor is at most 61.

The residual hypothesis excludes all these pairs. Lean proof by @Deldor14.
-/

namespace OMA.R_OeisA1146_conjecture_R1_H2_R1

open OMA.Hasler

/-- A prime-power predecessor forces k = 4. -/
theorem prime_power_pred {q t k : ℕ} (hq : q.Prime) (ht : 0 < t)
    (heq : k = q^t+1) (pass : k^4-1 ∣ 2^k-1) : k = 4 := by
  have hpow := pow_pos hq.pos t
  have hk : 1 < k := by omega
  have hd : q ∣ k-1 := by simpa [heq] using dvd_pow_self q ht.ne'
  have hf : k-1 ∣ k^4-1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow k 1 4
  have hlocal :=  (localIff hk).mp pass q 1 hq (by simpa using hd.trans hf)
  simp only [pow_one] at hlocal
  let g := k.gcd (q-1)
  have h₁ : g ∣ k := Nat.gcd_dvd_left _ _
  have h₂ : g ∣ q^t-1 := (Nat.gcd_dvd_right k (q-1)).trans (by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 t)
  have g2 := Nat.dvd_sub h₁ h₂
  rw [show k-(q^t-1) = 2 by omega] at g2
  have q3 : q ∣ 3 := hlocal.trans ((mersenneIff g 2).mpr g2)
  have eq3 := ((Nat.dvd_prime Nat.prime_three).mp q3).resolve_left hq.ne_one
  subst q
  by_cases h : t = 1
  · simpa [h] using heq
  · have t2 : 2 ≤ t := by omega
    have ds : 3^2 ∣ k-1 := by
      rw [heq, Nat.add_sub_cancel]
      exact pow_dvd_pow 3 t2
    exact False.elim (excludeSquares hk pass Nat.prime_three (by decide) (ds.trans hf))

/-- Only 16 can pass Hasler's divisibility test with a semiprime predecessor
having at least one prime factor at most 61. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → p ≤ 61 → q.Prime →
  (p*q+1)^4-1 ∣ 2^(p*q+1)-1 → p*q+1 = 16

/-- A local obstruction for mixed witnesses after excluding those predecessors. -/
def H2 : Prop :=
  ∀ e u : ℕ, 2 ≤ e → 1 < u → Odd u →
    let k := 2^e*u
    (∀ q : ℕ, q.Prime → q<1093 → ¬q^2 ∣ k^4-1) →
    (3∣k ∨ ∀ p ∈ ([7,13,19,37,61,67,73,79,97,103,139,151,163,181,193,199] : List ℕ),
      ¬p ∣ k^4-1) →
    (∀ q t : ℕ, q.Prime → 0 < t → k ≠ q^t+1) →
    (∀ p q : ℕ, p.Prime → p ≤ 61 → q.Prime → k ≠ p*q+1) →
    ∃ p j : ℕ, p.Prime ∧ 0<j ∧ p^j ∣ k^4-1 ∧ ¬p^j ∣ 2^(k.gcd (p-1))-1
end OMA.R_OeisA1146_conjecture_R1_H2_R1
end
-- STEP OeisA1146.conjecture.R1.H2.R1.H1
example : OMA.R_OeisA1146_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA1146_conjecture_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA1146.conjecture.R1.H2.R1.H1
-- END OeisA1146.conjecture.R1.H2.R1

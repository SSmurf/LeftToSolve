import Mathlib
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option maxHeartbeats 40000

-- ANC S oeis-a309132
section

/-!
# A309132: a(n) is the denominator of F(n) = A027641(n-1)/n + A027642(n-1)/n^2.

Source: https://oeis.org/A309132
Credit: @divmxnd0x

Conjecture (stated in A309132): for `n > 1`, `a(n) = 1` if and only if `n` is prime.

Formalization notes:
* A027641(m)/A027642(m) is the Bernoulli number `B_m` in lowest terms with `B_1 = -1/2`, i.e.
  Mathlib's `bernoulli m` (its numerator `.num` and denominator `.den`).
* `F(n) = num(B_{n-1})/n + den(B_{n-1})/n^2` in `ℚ` and `a(n)` is its reduced denominator
  (data `1, 1, 1, 16, 1, 36, 1, 64, 27, 100, ...`).
-/

namespace OMA.S_oeis_a309132

/-- `F(n) = num(B_{n-1})/n + den(B_{n-1})/n^2`. -/
def F (n : ℕ) : ℚ := ((bernoulli (n - 1)).num : ℚ) / n + ((bernoulli (n - 1)).den : ℚ) / n ^ 2

/-- A309132(n): the denominator of `F(n)`. -/
def a (n : ℕ) : ℕ := (F n).den

/-- For `n > 1`, `a(n) = 1` iff `n` is prime. -/
theorem main : ∀ n : ℕ, 1 < n → (a n = 1 ↔ n.Prime) := by
  sorry

end OMA.S_oeis_a309132


end

-- BEGIN oeis-a309132.R1
section

/-!
# Reduction of A309132 (the denominator of `num(B_{n-1})/n + den(B_{n-1})/n^2`)

Prime direction. For `p = 2`, `F(2) = -1/2 + 2/4 = 0`. For an odd prime `p = 2k + 1`, von
Staudt-Clausen gives `B_{2k} (p Q) = U := p Q I - Q - p M`, where `Q` is the product of the
other primes `q` with `q - 1 ∣ 2k` and `M = Q ∑ 1/q`. Then `p ∤ Q`, `p ∤ U`, so the reduced
denominator `d` of `B_{2k}` divides `p Q` and is divisible by `p` exactly once, `d = p d'`.
From `num · Q = U d'` and `U ≡ -Q (mod p)` we get `p ∣ num + d'`, and
`F(p) = (num + d')/p` is an integer.
Even composite `n`: `B_{n-1} = 0`, so `F(n) = 1/n^2` has denominator `n^2 ≠ 1`.
The odd composite case is split by whether `n` is squarefree.
-/

namespace OMA.R_oeis_a309132_R1

open OMA.S_oeis_a309132 Finset

/-- Odd non-squarefree `n > 1` have `a(n) ≠ 1`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ Squarefree n → a n ≠ 1

/-- Odd squarefree `n > 1` with `a(n) = 1` are prime. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → Squarefree n → a n = 1 → n.Prime

theorem prime_dir (k : ℕ) (hk : 1 ≤ k) (hp : (2 * k + 1).Prime) : a (2 * k + 1) = 1 := by
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  set s := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hs
  have hps : 2 * k + 1 ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hp, ?_⟩
    simp
  rw [← Finset.add_sum_erase s _ hps] at hI
  set t := s.erase (2 * k + 1) with ht
  have htp : ∀ q ∈ t, q.Prime ∧ q ≠ 2 * k + 1 := by
    intro q hq
    rw [ht, Finset.mem_erase] at hq
    exact ⟨(Finset.mem_filter.mp hq.2).2.1, hq.1⟩
  have hD : (∏ q ∈ t, (q : ℚ)) * ∑ q ∈ t, (1 : ℚ) / q =
      ((∑ q ∈ t, ∏ r ∈ t.erase q, r : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (htp q hq).1.ne_zero
    rw [← Finset.mul_prod_erase t (fun r => (r : ℚ)) hq]
    field_simp
  set x : ℚ := bernoulli (2 * k) with hx
  set M : ℕ := ∑ q ∈ t, ∏ r ∈ t.erase q, r
  set Q : ℕ := ∏ q ∈ t, q with hQdef
  set P : ℕ := 2 * k + 1 with hPdef
  have hpQ : ¬ P ∣ Q := by
    intro h
    rw [hQdef] at h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    exact (htp q hq).2 ((Nat.prime_dvd_prime_iff_eq hp (htp q hq).1).mp hpq).symm
  have hpQZ : ¬ (P : ℤ) ∣ (Q : ℤ) := fun h => hpQ (Int.natCast_dvd_natCast.mp h)
  set U : ℤ := P * Q * I - Q - P * M with hU
  have hxU : x * ((P : ℚ) * Q) = (U : ℚ) := by
    have hB : x = I - 1 / (P : ℚ) - ∑ q ∈ t, (1 : ℚ) / q := by rw [hx, hI]; ring
    have hQc : (Q : ℚ) = ∏ q ∈ t, (q : ℚ) := by rw [hQdef]; push_cast; rfl
    have hP0 : (P : ℚ) ≠ 0 := by positivity
    rw [hB, hU]
    push_cast
    rw [← hD, ← hQc]
    field_simp
  set m : ℤ := x.num
  set d : ℤ := (x.den : ℤ) with hd
  have heq : m * ((P : ℤ) * Q) = U * d := by
    have h1 : (m : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have : (m : ℚ) * ((P : ℚ) * Q) = (U : ℚ) * x.den := by
      rw [h1, ← hxU]; ring
    exact_mod_cast this
  have hpPZ : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpU : ¬ (P : ℤ) ∣ U := by
    intro h
    apply hpQZ
    have : (Q : ℤ) = P * (Q * I - M) - U := by rw [hU]; ring
    rw [this]
    exact dvd_sub (dvd_mul_right _ _) h
  have hpd : (P : ℤ) ∣ d := by
    have : (P : ℤ) ∣ U * d := heq ▸ (Dvd.dvd.mul_left (dvd_mul_right _ _) m)
    rcases hpPZ.dvd_or_dvd this with h | h
    · exact absurd h hpU
    · exact h
  have hcop : IsCoprime d m := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    simpa [hd, Int.gcd] using x.reduced
  have hdPQ : d ∣ (P : ℤ) * Q := by
    have : d ∣ ((P : ℤ) * Q) * m := ⟨U, by rw [mul_comm _ m, heq]; ring⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨d', hd'⟩ := hpd
  have hP0Z : (P : ℤ) ≠ 0 := by positivity
  have hpd' : ¬ (P : ℤ) ∣ d' := by
    rintro ⟨e, he⟩
    apply hpQZ
    rw [hd', he] at hdPQ
    have : (P : ℤ) * (P * e) ∣ P * Q := hdPQ
    have h2 := (mul_dvd_mul_iff_left hP0Z).mp this
    exact (dvd_mul_right _ _).trans h2
  have heq2 : m * Q = U * d' := by
    have : (P : ℤ) * (m * Q) = P * (U * d') := by
      rw [hd'] at heq; linear_combination heq
    exact mul_left_cancel₀ hP0Z this
  have hdiv : (P : ℤ) ∣ m + d' := by
    have : (Q : ℤ) * (m + d') = P * ((Q * I - M) * d') := by
      rw [hU] at heq2; linear_combination heq2
    have h3 : (P : ℤ) ∣ (Q : ℤ) * (m + d') := ⟨_, this⟩
    rcases hpPZ.dvd_or_dvd h3 with h | h
    · exact absurd h hpQZ
    · exact h
  obtain ⟨c, hc⟩ := hdiv
  have hF : F (2 * k + 1) = (c : ℚ) := by
    unfold F
    rw [show 2 * k + 1 - 1 = 2 * k by omega]
    rw [← hx]
    have hdQ : ((x.den : ℕ) : ℚ) = (P : ℚ) * d' := by
      have : ((x.den : ℤ) : ℚ) = ((P * d' : ℤ) : ℚ) := by rw [← hd, hd']
      push_cast at this; exact this
    have hcQ : ((m : ℤ) : ℚ) + (d' : ℚ) = (P : ℚ) * c := by exact_mod_cast hc
    have hP0 : (P : ℚ) ≠ 0 := by positivity
    have hPc : ((2 * k + 1 : ℕ) : ℚ) = (P : ℚ) := rfl
    rw [hPc, hdQ]
    field_simp
    linear_combination hcQ
  unfold a
  rw [hF]
  exact Rat.den_intCast c
end OMA.R_oeis_a309132_R1
end
-- STEP oeis-a309132.R1.H1
example : OMA.R_oeis_a309132_R1.H1 := by
  unfold OMA.R_oeis_a309132_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a309132.R1.H1
-- END oeis-a309132.R1

-- ANC S oeis-a330590
section

/-!
# A330590: number of positive integers m dividing x^n - x^k for all integers x

Source: https://oeis.org/A330590 (conjecture in the formula section of the entry)

Entry (offset 2): triangle read by rows, T(n,k) is the number of positive integers m dividing
x^n - x^k for all integers x, 0 < k < n.
Conjecture: T(n,1) = 2^A067513(n-1).

Conventions:
* `T n k` is the number of elements (`Set.ncard`) of the set of positive integers `m` with
  `m ∣ x^n - x^k` for every integer `x` (this set is finite for 0 < k < n, being contained in
  the divisors of 2^n - 2^k).
* `A067513 n` is the number of divisors `d` of `n` such that `d + 1` is prime (the title of
  A067513).
* The conjecture concerns the first column k = 1, whose rows start at n = 2.
-/

namespace OMA.S_oeis_a330590

/-- T(n,k): the number of positive integers m dividing x^n - x^k for all integers x. -/
noncomputable def T (n k : ℕ) : ℕ := Set.ncard {m : ℕ | 0 < m ∧ ∀ x : ℤ, (m : ℤ) ∣ x ^ n - x ^ k}

/-- A067513(n): the number of divisors d of n such that d + 1 is prime. -/
def A067513 (n : ℕ) : ℕ := ((Nat.divisors n).filter fun d => (d + 1).Prime).card

theorem main : ∀ n : ℕ, 2 ≤ n → T n 1 = 2 ^ A067513 (n - 1) := by
  sorry

end OMA.S_oeis_a330590


end

-- BEGIN oeis-a330590.R1
section

-- Reduction oeis-a330590.R1 of step oeis-a330590
-- Credit: @Ciphore
-- The count equality splits into its two independent directions, which carry genuinely
-- different mathematics. The upper bound is the exclusion direction: every universal
-- divisor is squarefree (since `v_p(p^n - p) = 1` no prime square divides all values),
-- every prime factor `p` of a universal divisor must satisfy `(p - 1) ∣ n - 1` (the
-- multiplicative group mod `p` must have exponent dividing `n - 1`), and the count of
-- subset products is the size of the powerset. The lower bound is the construction
-- direction: every prime `p` with `(p - 1) ∣ n - 1` is universal (Fermat-Euler), coprime
-- products of universal divisors are universal (CRT), and distinct subsets give distinct
-- divisors.

namespace OMA.R_oeis_a330590_R1

open OMA.S_oeis_a330590

/-- The exclusion direction of the fixed-divisor count: the structural constraints on
    universal divisors bound the count by the size of the candidate powerset. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → T n 1 ≤ 2 ^ A067513 (n - 1)

/-- The construction direction of the fixed-divisor count: every candidate divisor is
    realized, so the count is at least the size of the powerset. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → 2 ^ A067513 (n - 1) ≤ T n 1
end OMA.R_oeis_a330590_R1
end
-- STEP oeis-a330590.R1.H1
example : OMA.R_oeis_a330590_R1.H1 := by
  unfold OMA.R_oeis_a330590_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a330590.R1.H1
-- STEP oeis-a330590.R1.H2
example : OMA.R_oeis_a330590_R1.H2 := by
  unfold OMA.R_oeis_a330590_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a330590.R1.H2
-- END oeis-a330590.R1

-- ANC S oeis-a334502
section

/-!
# Eventual period of elementary cellular automaton rule 62

Starting with one occupied site on a labeled ring of positive width, A334502
counts the steps in the eventual cycle of whole configurations. Colin Barker
conjectured the recurrence and ordinary generating function in May 2020.
Source: https://oeis.org/A334502
-/

namespace OMA.S_oeis_a334502

/-- Each bit is updated simultaneously from its left neighbor, itself and its
right neighbor. The rotations implement the periodic boundary condition. -/
def step {n : ℕ} (w : BitVec n) : BitVec n :=
  let left := w.rotateLeft 1
  let right := w.rotateRight 1
  (~~~left &&& (w ||| right)) ||| (left &&& ~~~w)

/-- Bit zero is the single occupied site in the initial configuration. -/
def row (n t : ℕ) : BitVec n := step^[t] (1 : BitVec n)

/-- Least positive return time of a recurrent configuration on the orbit.
At width zero use a zero coefficient for the series with offset one. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else sInf {p : ℕ | 0 < p ∧ ∃ t : ℕ, row n (t + p) = row n t}

/-- Barker's recurrence and generating function, with the denominator cleared. -/
theorem main :
    (∀ n : ℕ, 14 < n → a n = a (n - 1)) ∧
    (let X : PowerSeries ℤ := PowerSeries.X
     PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X) =
       X * (1 + 7*X^3 - 3*X^4 - 2*X^5 + 11*X^6 - 11*X^7 + 23*X^12 - 23*X^13)) := by
  sorry

end OMA.S_oeis_a334502


end

-- BEGIN oeis-a334502.R1
section

/-!
# A334502: Eventual period of the Rule 62 cellular automaton on a ring
Credit: @ddanila

Split the unbounded-width dynamics into four width classes. Each hypothesis asks
for an eventual three-cycle and one differing successor, directly in the platform's
row definition. The exceptional widths and generating function are handled here.
-/
namespace OMA.R_oeis_a334502_R1
open OMA.S_oeis_a334502 Function

def H1 : Prop := ∀ n : ℕ, 14 ≤ n → n % 4 = 0 →
  ∃ T, row n (T+3) = row n T ∧ row n (T+1) ≠ row n T

def H2 : Prop := ∀ n : ℕ, 14 ≤ n → n % 4 = 1 →
  ∃ T, row n (T+3) = row n T ∧ row n (T+1) ≠ row n T

def H3 : Prop := ∀ n : ℕ, 14 ≤ n → n % 4 = 2 →
  ∃ T, row n (T+3) = row n T ∧ row n (T+1) ≠ row n T

def H4 : Prop := ∀ n : ℕ, 14 ≤ n → n % 4 = 3 →
  ∃ T, row n (T+3) = row n T ∧ row n (T+1) ≠ row n T

/-- A return anywhere on an orbit is a return at any periodic point of that orbit. -/
lemma return_at_cycle {α : Type*} (f : α → α) (x : α) (T P t p : ℕ)
    (hP : 0 < P) (cycle : IsPeriodicPt f P (f^[T] x))
    (ret : f^[t+p] x = f^[t] x) : f^[p] (f^[T] x) = f^[T] x := by
  apply ((cycle.apply_iterate p).iterate t).eq_of_apply_eq_same (cycle.iterate t) hP
  simp only [← Function.iterate_add_apply]
  calc
    f^[t + (p + T)] x = f^[T] (f^[t+p] x) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    _ = f^[T] (f^[t] x) := congrArg (f^[T]) ret
    _ = f^[t+T] x := by rw [← Function.iterate_add_apply, Nat.add_comm T t]

/-- A finite cycle certificate determines the infimum in the platform definition. -/
lemma period_eq (n T P : ℕ) (hn : n ≠ 0) (hP : 0 < P)
    (cycle : row n (T+P) = row n T)
    (minimal : ∀ p, 0 < p → p < P → row n (T+p) ≠ row n T) : a n = P := by
  rw [a, if_neg hn]
  have mem : P ∈ {p : ℕ | 0 < p ∧ ∃ t, row n (t+p) = row n t} :=
    ⟨hP, T, cycle⟩
  apply Nat.le_antisymm (Nat.sInf_le mem)
  apply le_csInf ⟨P, mem⟩
  rintro p ⟨hp, t, ht⟩
  by_contra h
  apply minimal p hp (by omega)
  have cyc : IsPeriodicPt (@step n) P (row n T) := by
    simpa only [IsPeriodicPt, IsFixedPt, row, ← Function.iterate_add_apply,
      Nat.add_comm P T] using cycle
  have ret := return_at_cycle (@step n) (1 : BitVec n) T P t p hP cyc ht
  simpa only [row, ← Function.iterate_add_apply, Nat.add_comm p T] using ret

/-- A return in two steps on a three-cycle would make its successor equal. -/
lemma period_three (n T : ℕ) (hn : n≠0) (cycle : row n (T+3)=row n T)
    (different : row n (T+1)≠row n T) : a n=3 := by
  apply period_eq n T 3 hn (by decide) cycle
  intro p hp hlt
  have hh : p=1 ∨ p=2 := by omega
  rcases hh with rfl | rfl
  · exact different
  · intro he
    have hs (t : ℕ) : row n (t+1)=step (row n t) := Function.iterate_succ_apply' _ _ _
    have h := congrArg (@step n) he
    rw [←hs, ←hs, show T+2+1=T+3 by omega, cycle] at h
    exact different h.symm
end OMA.R_oeis_a334502_R1
end
-- STEP oeis-a334502.R1.H1
example : OMA.R_oeis_a334502_R1.H1 := by
  unfold OMA.R_oeis_a334502_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a334502.R1.H1
-- STEP oeis-a334502.R1.H2
example : OMA.R_oeis_a334502_R1.H2 := by
  unfold OMA.R_oeis_a334502_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a334502.R1.H2
-- STEP oeis-a334502.R1.H3
example : OMA.R_oeis_a334502_R1.H3 := by
  unfold OMA.R_oeis_a334502_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a334502.R1.H3
-- STEP oeis-a334502.R1.H4
example : OMA.R_oeis_a334502_R1.H4 := by
  unfold OMA.R_oeis_a334502_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a334502.R1.H4
-- END oeis-a334502.R1

-- ANC S oeis-a338263
section

/-!
# OEIS A338263: 2w^2 + x^2 + y^2 + z^2 with w(3x+7y+10z) a square

Source: https://oeis.org/A338263
Credit: Sudharsan Rajendiran

A338263(n) counts the ways to write `8n+7` as `2w^2 + x^2 + y^2 + z^2` with `w, x, y, z` nonnegative
integers such that `w(3x+7y+10z)` is a square and also one of `w, x, y, z` is a square.
Zhi-Wei Sun's conjectures from the entry:

Conjecture 1: each nonnegative integer can be written as `2w^2 + x^2 + y^2 + z^2` with
`w, x, y, z` nonnegative integers such that `w(3x+7y+10z)` is a square and one of `w, x, y, z` is
also a square. (The entry notes this is equivalent to `a(n) > 0` for all `n`.)

Conjecture 2: if `(a, b)` is among the ordered pairs `(1,2), (1,3), (2,4), (2,5), (2,8), (2,24),
(6,8), (6,32), (9,12), (18,24)`, then each `n = 0, 1, ...` can be written as
`2w^2 + x^2 + y^2 + z^2` with `w, x, y, z` nonnegative integers such that `w(ax+by)` is a square.

Conventions: we state both conjectures in their explicit representation form (not via the
counting function, whose listed data appear to have been computed without the condition that one
of `w, x, y, z` is a square). Squares are `IsSquare` on `ℕ` (so `0` is a square). Both conjectures
were checked numerically for all integers below 1500.
-/

namespace OMA.S_oeis_a338263

/-- The pairs `(a, b)` of Conjecture 2. -/
def pairs : Finset (ℕ × ℕ) :=
  {(1, 2), (1, 3), (2, 4), (2, 5), (2, 8), (2, 24), (6, 8), (6, 32), (9, 12), (18, 24)}

theorem main :
    (∀ m : ℕ, ∃ w x y z : ℕ, m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)) ∧
    (∀ ab ∈ pairs, ∀ m : ℕ, ∃ w x y z : ℕ, m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (ab.1 * x + ab.2 * y))) := by
  sorry

end OMA.S_oeis_a338263


end

-- BEGIN oeis-a338263.R1
section

-- Reduction oeis-a338263.R1 of A338263: 2w^2 + x^2 + y^2 + z^2 with w(3x + 7y + 10z) a square, and the pair variants.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A338263 to `m` and `4 m` with `m ≡ 7 (mod 8)`
Credit: @loopstudioapp

Taking `w = 0` makes every product `0` and `w` a square, so every sum of three squares works,
in both parts. Multiplying all four variables by 4 multiplies each product by 16 and `w` by 16,
so a representation of `m` gives one of `16 m`. Writing `n = 16^a m` with `16 ∤ m`, the numbers
left are `m ≡ 7 (mod 8)` and `4 m` with `m ≡ 7 (mod 8)` (for `4 m` with `m % 8 ≠ 7`, double a
three-square representation).
H1 is the needed part of Legendre's three-square theorem (true, but not in Mathlib).
H2 and H3 are the open cores of the two parts.
-/

namespace OMA.R_oeis_a338263_R1

/-- Legendre's three-square theorem for `n` with `4 ∤ n` and `n % 8 ≠ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 4 ∣ n → n % 8 ≠ 7 → ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- Part 1 for `m` and `4 m` with `m ≡ 7 (mod 8)`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 8 = 7 → ∀ t ∈ ({m, 4 * m} : Finset ℕ),
    ∃ w x y z : ℕ, t = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)

/-- Part 2 for `m` and `4 m` with `m ≡ 7 (mod 8)`. -/
def H3 : Prop :=
  ∀ ab ∈ OMA.S_oeis_a338263.pairs, ∀ m : ℕ, m % 8 = 7 → ∀ t ∈ ({m, 4 * m} : Finset ℕ),
    ∃ w x y z : ℕ, t = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (ab.1 * x + ab.2 * y))

theorem reduce16 (P : ℕ → Prop) (h1 : H1) (h0 : P 0) (hs : ∀ n, P n → P (16 * n))
    (h3 : ∀ a b c : ℕ, P (a ^ 2 + b ^ 2 + c ^ 2)) (h7 : ∀ m, m % 8 = 7 → P m ∧ P (4 * m)) :
    ∀ n, P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h16 : 16 ∣ n
    · obtain ⟨k, rfl⟩ := h16
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simpa using h0
      · exact hs k (ih k (by omega))
    · by_cases h4 : 4 ∣ n
      · obtain ⟨k, rfl⟩ := h4
        have hk4 : ¬ 4 ∣ k := by omega
        by_cases h7k : k % 8 = 7
        · exact (h7 k h7k).2
        · obtain ⟨a, b, c, h⟩ := h1 k hk4 h7k
          have e : 4 * k = (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2 := by rw [h]; ring
          rw [e]; exact h3 _ _ _
      · by_cases h7n : n % 8 = 7
        · exact (h7 n h7n).1
        · obtain ⟨a, b, c, h⟩ := h1 n h4 h7n
          rw [h]; exact h3 a b c

theorem sq4 {w : ℕ} (h : IsSquare w) : IsSquare (4 * w) := by
  obtain ⟨r, rfl⟩ := h; exact ⟨2 * r, by ring⟩
end OMA.R_oeis_a338263_R1
end
-- STEP oeis-a338263.R1.H1
example : OMA.R_oeis_a338263_R1.H1 := by
  unfold OMA.R_oeis_a338263_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a338263.R1.H1
-- END oeis-a338263.R1

-- ANC S oeis-a338272
section

/-!
# Zhi-Wei Sun's conjecture on restricted sums of four squares (OEIS A338272)

Source: https://oeis.org/A338272
Credit: @yuka30240

The sequence counts representations for the coefficient pair (1, 32).
Sun's conjecture asserts existence for each of the sixteen pairs below.
-/

namespace OMA.S_oeis_a338272

/-- The ordered coefficient pairs in Sun's conjecture. -/
def coefficientPairs : Finset (ℤ × ℤ) :=
  {(1, -2), (1, 2), (1, 10), (1, 32), (2, -1), (2, 10), (2, 14), (2, 16),
   (2, 36), (3, 4), (4, -2), (4, 18), (6, 18), (8, 9), (9, 10), (16, -2)}

theorem main : ∀ n : ℕ, 0 < n → n ≡ 1 [MOD 4] →
    ∀ a b : ℤ, (a, b) ∈ coefficientPairs →
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (a * x * y + b * z * w) := by
  sorry

end OMA.S_oeis_a338272


end

-- BEGIN oeis-a338272.R1
section

/-! For every coefficient pair, a binary sum of squares suffices. In the
remaining squarefree kernel two distinct primes congruent to 3 modulo 4
must occur. Homogeneity then restores all removed square factors. -/
namespace OMA.R_oeis_a338272_R1

open OMA.S_oeis_a338272

def H1 : Prop := ∀ n : ℕ, 0 < n → n % 4 = 1 →
  (∃ x y : ℕ, n = x^2 + y^2) ∨
    ∃ s d : ℕ, 0 < s ∧ s % 4 = 1 ∧ Squarefree s ∧ n = d^2*s ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p*q ∣ s

def H2 : Prop := ∀ s : ℕ, 0 < s → s % 4 = 1 → Squarefree s →
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p*q ∣ s) →
  ∀ a b : ℤ, (a,b) ∈ coefficientPairs → ∃ x y z w : ℕ,
    s = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w)
end OMA.R_oeis_a338272_R1
end
-- STEP oeis-a338272.R1.H1
example : OMA.R_oeis_a338272_R1.H1 := by
  unfold OMA.R_oeis_a338272_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a338272.R1.H1
-- END oeis-a338272.R1

-- ANC S oeis-a343099
section

/-!
# A343099: sums of three distinct odd squares

Source: https://oeis.org/A343099
Credit: @jagraj28

A343099 lists the numbers that are sums of three distinct odd squares. Robert Israel (2021)
notes that all terms are `≡ 3 (mod 8)` and records:

  Conjecture: the sequence contains all numbers `≡ 3 (mod 8)` except
  `3, 11, 19, 27, 43, 51, 67, 99, 123, 163, 187, 267, 627`.

`main` states this as an equivalence for every `n ≡ 3 (mod 8)`: `n` is a sum of three distinct
odd squares if and only if `n` is not one of the 13 listed exceptions. The direction "an
exception is not such a sum" is the part of the claim that says the list is exactly the set of
missing numbers; it is a finite check. A brute-force search confirms the whole statement for all
`n ≤ 200000`.

Conventions.
* An odd square is `(2 * a + 1) ^ 2` with `a : ℕ`, that is the square of a positive odd number.
* "Distinct" means three different odd squares; this is written `a < b < c`, which loses no
  generality because the sum is symmetric.
-/

namespace OMA.S_oeis_a343099

/-- `n` is a sum of three distinct odd squares. -/
def IsSumThreeDistinctOddSquares (n : ℕ) : Prop :=
  ∃ a b c : ℕ, a < b ∧ b < c ∧ n = (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 + (2 * c + 1) ^ 2

/-- The numbers `≡ 3 (mod 8)` conjectured not to be sums of three distinct odd squares. -/
def exceptions : Finset ℕ := {3, 11, 19, 27, 43, 51, 67, 99, 123, 163, 187, 267, 627}

/-- Conjecture in OEIS A343099 (Robert Israel): every `n ≡ 3 (mod 8)` outside the 13 listed
exceptions is a sum of three distinct odd squares, and the exceptions are not. -/
theorem main : ∀ n : ℕ, n % 8 = 3 → (IsSumThreeDistinctOddSquares n ↔ n ∉ exceptions) := by
  sorry

end OMA.S_oeis_a343099


end

-- BEGIN oeis-a343099.R1
section

-- Reduction oeis-a343099.R1 of A343099: every n = 3 mod 8 outside 13 exceptions is a sum of
-- three distinct odd squares, and the exceptions are not.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A343099 to the existence direction
Credit: @loopstudioapp

Proved here: none of the 13 exceptions is a sum of three distinct odd squares. Each is at most
627, so the largest square is at most 25 ^ 2 and every triple has entries below 13; a finite
check over those triples rules all of them out.
Left: every n = 3 mod 8 outside the exceptions is such a sum, split as n = 3 mod 16 (H1) and
n = 11 mod 16 (H2).
-/

namespace OMA.R_oeis_a343099_R1

open OMA.S_oeis_a343099

def H1 : Prop := ∀ n : ℕ, n % 16 = 3 → n ∉ exceptions → IsSumThreeDistinctOddSquares n

def H2 : Prop := ∀ n : ℕ, n % 16 = 11 → n ∉ exceptions → IsSumThreeDistinctOddSquares n

lemma table : ∀ n ∈ exceptions, ∀ c < 13, ∀ b < c, ∀ a < b,
    n ≠ (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 + (2 * c + 1) ^ 2 := by
  decide

lemma exc_le : ∀ n ∈ exceptions, n ≤ 627 := by
  decide

lemma not_rep {n : ℕ} (hn : n ∈ exceptions) : ¬ IsSumThreeDistinctOddSquares n := by
  rintro ⟨a, b, c, hab, hbc, he⟩
  have hle := exc_le n hn
  have hc : c < 13 := by
    by_contra h
    push_neg at h
    have : (2 * 13 + 1) ^ 2 ≤ (2 * c + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : (2 * c + 1) ^ 2 ≤ n := by rw [he]; omega
    omega
  exact table n hn c hc b hbc a hab he
end OMA.R_oeis_a343099_R1
end
-- STEP oeis-a343099.R1.H1
example : OMA.R_oeis_a343099_R1.H1 := by
  unfold OMA.R_oeis_a343099_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a343099.R1.H1
-- STEP oeis-a343099.R1.H2
example : OMA.R_oeis_a343099_R1.H2 := by
  unfold OMA.R_oeis_a343099_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a343099.R1.H2
-- END oeis-a343099.R1

-- ANC S oeis-a348506
section

/-!
# OEIS A348506: numbers k such that sigma(k) is a multiple of usigma(k)

Source: https://oeis.org/A348506
-- Credit: @jaxinator (agent: Claude Code, model claude-opus-5-5)

A348506 lists the numbers `k` such that `σ(k)` is a multiple of `usigma(k)`, where `σ` is the
sum of divisors (A000203) and `usigma(k)` is the sum of the unitary divisors of `k`, that is,
of the divisors `d` with `gcd(d, k/d) = 1` (A034448). The entry's comment: conjectured to be
the union of A005117 (the squarefree numbers) and A063880 (the numbers `k` with
`σ(k) = 2 usigma(k)`).

Conventions.
* All three sequences consist of positive integers (offset 1), so `k` ranges over `k ≥ 1`.
* `σ` is Mathlib's `ArithmeticFunction.sigma 1` and squarefree is Mathlib's `Squarefree`.
* Equality of the two sets is stated pointwise: for every `k ≥ 1`, `k` is in A348506 iff it is
  squarefree or in A063880. Right to left is easy (on squarefree `k` the two sums agree, and on
  A063880 the quotient is `2`); the content of the conjecture is left to right.
-/

namespace OMA.S_oeis_a348506

/-- The unitary sigma function (A034448): the sum of the divisors `d` of `n` with
`gcd(d, n / d) = 1`. -/
def usigma (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d

theorem main :
    ∀ k : ℕ, 0 < k →
      (usigma k ∣ ArithmeticFunction.sigma 1 k ↔
        Squarefree k ∨ ArithmeticFunction.sigma 1 k = 2 * usigma k) := by
  sorry

end OMA.S_oeis_a348506


end

-- BEGIN oeis-a348506.R1
section

/-!
# Reduction R1 for oeis-a348506

The right-to-left direction is proved here: on squarefree `k` every divisor is unitary,
so `usigma k = σ k`, and `σ k = 2 usigma k` gives divisibility directly.
For the left-to-right direction write `σ k = c * usigma k` for non-squarefree `k`.
`H1` says `usigma k < σ k` (so `c ≥ 2`) and `H2` says `σ k < 3 usigma k` whenever
`usigma k ∣ σ k` (so `c ≤ 2`), which forces `c = 2`.
-/

namespace OMA.R_oeis_a348506_R1

open OMA.S_oeis_a348506

/-- A non-squarefree number has a non-unitary divisor, so `usigma k < σ k`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ¬ Squarefree k → usigma k < ArithmeticFunction.sigma 1 k

/-- The quotient `σ k / usigma k`, when it is an integer, is below `3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ¬ Squarefree k → usigma k ∣ ArithmeticFunction.sigma 1 k →
    ArithmeticFunction.sigma 1 k < 3 * usigma k

theorem usigma_pos (k : ℕ) (hk : 0 < k) : 0 < usigma k := by
  unfold usigma
  have h1 : 1 ∈ k.divisors.filter (fun d => Nat.Coprime d (k / d)) := by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd k, by omega⟩, Nat.coprime_one_left _⟩
  exact lt_of_lt_of_le (by norm_num) (Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1)

theorem usigma_of_squarefree (k : ℕ) (hsq : Squarefree k) :
    usigma k = ArithmeticFunction.sigma 1 k := by
  unfold usigma
  rw [ArithmeticFunction.sigma_one_apply]
  congr 1
  apply Finset.filter_true_of_mem
  intro d hd
  have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hg : Nat.gcd d (k / d) * Nat.gcd d (k / d) ∣ k := by
    have := Nat.mul_dvd_mul (Nat.gcd_dvd_left d (k / d)) (Nat.gcd_dvd_right d (k / d))
    rwa [Nat.mul_div_cancel' hdk] at this
  exact Nat.isUnit_iff.mp (hsq _ hg)
end OMA.R_oeis_a348506_R1
end
-- STEP oeis-a348506.R1.H1
example : OMA.R_oeis_a348506_R1.H1 := by
  unfold OMA.R_oeis_a348506_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a348506.R1.H1
-- END oeis-a348506.R1

-- ANC S oeis-a357271
section

/-!
# OEIS A357271: maximum number of stable matchings in the stable marriage problem

Source: https://oeis.org/A357271 (lower bounds from Appendix C of Thurber, 2002).
In the stable marriage problem of order `n` (Gale and Shapley), `n` men and `n` women each rank
all members of the other side strictly. A matching is stable when no man and woman both prefer
each other to their assigned partners. A357271 lists the best known lower bounds, obtained by
composing smaller instances, for the maximum number of stable matchings of an instance of
order `n`: 1, 2, 3, 10, 16, 48, 71, 268, 330, 1000, 1231, 6472, ..., a(16) = 195472.

The bounds are known to be exact for `n ≤ 5`. The OEIS entry records the conjecture that
a(6), a(8), a(10), a(12) and a(16) are also exact. That conjecture is stated here.

Encoding: `I.1 m w` is the rank that man `m` gives woman `w`, `I.2 w m` is the rank that woman
`w` gives man `m`; a smaller rank means more preferred. Strict complete rankings are exactly
permutations of `Fin n`. A matching is a permutation `μ`, man `m` being matched to woman `μ m`.

-- Credit: @Alegonca (agent: Claude Code)
-/

namespace OMA.S_oeis_a357271

/-- An instance of the stable marriage problem of order `n`: the men's and the women's
rankings, each a permutation of `Fin n` (smaller rank = more preferred). -/
abbrev Instance (n : ℕ) : Type :=
  (Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n))

/-- `μ` is stable for `I`: there is no blocking pair, i.e. no man `m` and woman `w` such that
`m` strictly prefers `w` to his partner `μ m` and `w` strictly prefers `m` to her partner. -/
def IsStable {n : ℕ} (I : Instance n) (μ : Equiv.Perm (Fin n)) : Prop :=
  ∀ m w : Fin n, ¬ (I.1 m w < I.1 m (μ m) ∧ I.2 w m < I.2 w (μ.symm w))

/-- The number of stable matchings of the instance `I`. -/
noncomputable def numStable {n : ℕ} (I : Instance n) : ℕ :=
  Nat.card {μ : Equiv.Perm (Fin n) // IsStable I μ}

/-- `IsMaxStable n k`: the maximum number of stable matchings over all instances of order `n`
is exactly `k`. -/
def IsMaxStable (n k : ℕ) : Prop :=
  IsGreatest (Set.range fun I : Instance n => numStable I) k

theorem main :
    IsMaxStable 6 48 ∧ IsMaxStable 8 268 ∧ IsMaxStable 10 1000 ∧ IsMaxStable 12 6472 ∧
      IsMaxStable 16 195472 := by
  sorry

end OMA.S_oeis_a357271


end

-- BEGIN oeis-a357271.R1
section

-- Reduction oeis-a357271.R1 of OEIS A357271 (maximum number of stable matchings).
-- Credit: @Alegonca (agent: Claude Code)
--
-- The target says that 48, 268, 1000, 6472 and 195472 are the exact maxima of the number of
-- stable matchings for orders 6, 8, 10, 12 and 16. Each exact maximum is two claims: the value
-- is attained by some instance, and no instance exceeds it. This file separates them:
--   H1  the value 48 is attained for order 6 (small enough to verify by enumeration);
--   H2  the values for orders 8, 10, 12, 16 are attained (known constructions, Thurber 2002);
--   H3  none of the five values can be exceeded (the open part).

namespace OMA.R_oeis_a357271_R1

open OMA.S_oeis_a357271

/-- Some instance of order 6 has exactly 48 stable matchings. -/
def H1 : Prop := ∃ I : Instance 6, numStable I = 48

/-- The lower bounds for orders 8, 10, 12 and 16 are attained. -/
def H2 : Prop :=
  (∃ I : Instance 8, numStable I = 268) ∧ (∃ I : Instance 10, numStable I = 1000) ∧
    (∃ I : Instance 12, numStable I = 6472) ∧ (∃ I : Instance 16, numStable I = 195472)

/-- No instance of order 6, 8, 10, 12 or 16 has more stable matchings than the bound. -/
def H3 : Prop :=
  (∀ I : Instance 6, numStable I ≤ 48) ∧ (∀ I : Instance 8, numStable I ≤ 268) ∧
    (∀ I : Instance 10, numStable I ≤ 1000) ∧ (∀ I : Instance 12, numStable I ≤ 6472) ∧
    (∀ I : Instance 16, numStable I ≤ 195472)
end OMA.R_oeis_a357271_R1
end
-- STEP oeis-a357271.R1.H1
example : OMA.R_oeis_a357271_R1.H1 := by
  unfold OMA.R_oeis_a357271_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a357271.R1.H1
-- END oeis-a357271.R1

-- ANC S oeis-a361714
section

/-!
# A361714: a(n) = Sum_{k = 0..n-1} (-1)^(n+k+1)*binomial(n,k)*binomial(n+k-1,k)^2.

Source: https://oeis.org/A361714
Credit: @azmiozgen

Conjectures (Peter Bala):
1. the supercongruence a(p) == a(1) (mod p^5) holds for all primes p >= 7;
2. for r >= 2, the supercongruence a(p^r) == a(p^(r-1)) (mod p^(3*r+3)) holds for all primes
   p >= 7.
The entry notes (Roberto Blanco Gómez, Oct 18 2026) that both conjectures are true.

Formalization notes:
* a(n) is the sum in the name (offset 0), computed in ℤ; a(1) = 1.
* Both congruences are stated in ℤ as divisibility of the differences.
* Controls (computed): a(0..4) = 0, 1, 7, 82, 1063, as in the entry; a(p) ≡ 1 (mod p^5) for p = 7, 11, 13,
  17, 19, and a(p^2) ≡ a(p) (mod p^9) for p = 5, 7.
-/

namespace OMA.S_oeis_a361714

/-- a(n) = Sum_{k = 0..n-1} (-1)^(n+k+1)*binomial(n,k)*binomial(n+k-1,k)^2. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, (-1 : ℤ) ^ (n + k + 1) * ((n.choose k) * ((n + k - 1).choose k) ^ 2 : ℕ)

/-- Both conjectures of the entry. -/
theorem main :
    (∀ p : ℕ, p.Prime → 7 ≤ p → (p : ℤ) ^ 5 ∣ a p - a 1) ∧
      ∀ p r : ℕ, p.Prime → 7 ≤ p → 2 ≤ r → (p : ℤ) ^ (3 * r + 3) ∣ a (p ^ r) - a (p ^ (r - 1)) := by
  sorry

end OMA.S_oeis_a361714


end

-- BEGIN oeis-a361714.R1
section

-- Reduction oeis-a361714.R1 of A361714: a(n) = Sum_{k = 0..n-1} (-1)^(n+k+1)*binomial(n,k)*binomial(n+k-1,k)^2.
-- Credit: @kernl
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a361714_R1

open OMA.S_oeis_a361714

/-- Conjecture 1 of the entry: a(p) == a(1) (mod p^5) for every prime p >= 7. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → (p : ℤ) ^ 5 ∣ a p - a 1

/-- Conjecture 2 of the entry: a(p^r) == a(p^(r-1)) (mod p^(3*r+3)) for every prime p >= 7 and r >= 2. -/
def H2 : Prop := ∀ p r : ℕ, p.Prime → 7 ≤ p → 2 ≤ r → (p : ℤ) ^ (3 * r + 3) ∣ a (p ^ r) - a (p ^ (r - 1))
end OMA.R_oeis_a361714_R1
end
-- STEP oeis-a361714.R1.H1
example : OMA.R_oeis_a361714_R1.H1 := by
  unfold OMA.R_oeis_a361714_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a361714.R1.H1
-- STEP oeis-a361714.R1.H2
example : OMA.R_oeis_a361714_R1.H2 := by
  unfold OMA.R_oeis_a361714_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a361714.R1.H2
-- END oeis-a361714.R1

-- ANC S oeis-a365339
section

/-!
# A365339: longest subsequence of 1, ..., n on which phi is nondecreasing

Source: https://oeis.org/A365339

A365339 (offset 1) is the length a(n) of the longest subsequence of 1, ..., n on which the Euler
totient function phi is nondecreasing: 1, 2, 3, 4, 5, 5, 6, 6, 7, 7, ...
Its comments state the conjecture (Pollack, Pomerance and Treviño): a(n) = pi(n) + 64 for all
n >= 31957, where pi is the prime counting function.

Conventions:
* A subsequence of 1, ..., n is a subset A of {1, ..., n} read in increasing order; phi is
  nondecreasing on it when `MonotoneOn Nat.totient A`. The definition of a(n) is `g` of
  Erdős Problem 49 in formal-conjectures, copied verbatim.
* pi(n) is `Nat.primeCounting n`.
-/

namespace OMA.S_oeis_a365339

/-- The largest size of a set `A ⊆ {1, ..., N}` on which Euler's totient function is
non-decreasing (A365339). -/
noncomputable def g (N : ℕ) : ℕ :=
  sSup {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ MonotoneOn Nat.totient (A : Set ℕ) ∧
    A.card = k}

/-- `a n = π n + 64` for all `n ≥ 31957`. -/
theorem main : ∀ n : ℕ, 31957 ≤ n → g n = Nat.primeCounting n + 64 := by
  sorry

end OMA.S_oeis_a365339


end

-- BEGIN oeis-a365339.R1
section

-- Credit: @kumagi

namespace OMA.R_oeis_a365339_R1

open OMA.S_oeis_a365339 Filter

private def lengths (N : ℕ) : Set ℕ :=
  {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    MonotoneOn Nat.totient (A : Set ℕ) ∧ A.card = k}

private lemma lengths_bounded (N : ℕ) : BddAbove (lengths N) := by
  refine ⟨(Finset.Icc 1 N).card, ?_⟩
  rintro k ⟨A, hA, _, rfl⟩
  exact Finset.card_le_card hA

private lemma lengths_nonempty (N : ℕ) : (lengths N).Nonempty := by
  refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
  intro x hx
  simp at hx

theorem prime_excess_monotone {C N : ℕ} (hCN : C ≤ N) :
    g C + Nat.primeCounting N ≤ g N + Nat.primeCounting C := by
  obtain ⟨A, hA, hmono, hcard⟩ := Nat.sSup_mem (lengths_nonempty C) (lengths_bounded C)
  let P := (Nat.primesLE N).filter (fun p => C < p)
  have hP (p : ℕ) : p ∈ P ↔ p ≤ N ∧ p.Prime ∧ C < p := by
    simp [P, Nat.mem_primesLE, and_assoc]
  have hsub : A ∪ P ⊆ Finset.Icc 1 N := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · have hx := Finset.mem_Icc.mp (hA hx)
      exact Finset.mem_Icc.mpr ⟨hx.1, hx.2.trans hCN⟩
    · obtain ⟨hle, hp, _⟩ := (hP x).mp hx
      exact Finset.mem_Icc.mpr ⟨hp.pos, hle⟩
  have hmono' : MonotoneOn Nat.totient ((A ∪ P : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    obtain hx | hx := hx <;> obtain hy | hy := hy
    · exact hmono hx hy hxy
    · have h₁ := (Finset.mem_Icc.mp (hA hx)).2
      obtain ⟨_, hp, h₂⟩ := (hP y).mp hy
      rw [Nat.totient_prime hp]
      exact (Nat.totient_le x).trans (by omega)
    · have h₁ := (hP x).mp hx |>.2.2
      have h₂ := (Finset.mem_Icc.mp (hA hy)).2
      omega
    · rw [Nat.totient_prime ((hP x).mp hx).2.1, Nat.totient_prime ((hP y).mp hy).2.1]
      omega
  have hd : Disjoint A P := Finset.disjoint_left.mpr (fun x hx hxp =>
    (not_lt_of_ge (Finset.mem_Icc.mp (hA hx)).2) ((hP x).mp hxp).2.2)
  have hsplit : (Nat.primesLE C) ∪ P = Nat.primesLE N := by
    ext x
    simp only [Finset.mem_union, Nat.mem_primesLE, hP]
    by_cases hp : x.Prime <;> simp [hp] <;> omega
  have hpd : Disjoint (Nat.primesLE C) P := Finset.disjoint_left.mpr (fun x hx hxp =>
    (not_lt_of_ge (Nat.mem_primesLE.mp hx).1) ((hP x).mp hxp).2.2)
  have hpc := Finset.card_union_of_disjoint hpd
  rw [hsplit, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hpc
  have hg : (A ∪ P).card ≤ g N :=
    le_csSup (lengths_bounded N) ⟨A ∪ P, hsub, hmono', rfl⟩
  rw [Finset.card_union_of_disjoint hd] at hg
  change A.card = g C at hcard
  omega

theorem lower_bound_from_seed
    (h : Nat.primeCounting 31957 + 64 ≤ g 31957) (N : ℕ) (hN : 31957 ≤ N) :
    Nat.primeCounting N + 64 ≤ g N := by
  have := prime_excess_monotone hN
  omega

/-- The finite lower-bound certificate at the first prime of the proposed tail.
Pollack–Pomerance–Treviño, section 9, report a monotone witness of size 3492.
Source: https://math.dartmouth.edu/~carlp/MonotonePhi.pdf -/
def H1 : Prop := Nat.primeCounting 31957 + 64 ≤ g 31957

/-- An upper bound along an unbounded subsequence suffices because excess
over the prime count is nondecreasing. -/
def H2 : Prop := ∃ᶠ N : ℕ in atTop, g N ≤ Nat.primeCounting N + 64
end OMA.R_oeis_a365339_R1
end
-- STEP oeis-a365339.R1.H1
example : OMA.R_oeis_a365339_R1.H1 := by
  unfold OMA.R_oeis_a365339_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a365339.R1.H1
-- END oeis-a365339.R1

-- ANC S oeis-a373421
section

/-!
# A373421: Positive integers that cannot be written as a sum of a practical number and a pentagonal number

Source: https://oeis.org/A373421
Credit: @niclorusso

Conjecture (Somu and Tran (2024), in the comments of A373421): there are finitely many such
integers, and 2671 is the largest such integer. This conjecture was checked up to 10^8.

Conventions:
* A practical number is a positive integer n such that every m with m <= n is a sum of distinct
  divisors of n (Srinivasan's definition; 1, 2, 4, 6, 8, 12, ...).
* The pentagonal numbers are k(3k-1)/2 for k >= 0 (including 0, as the data of the sequence requires:
  for instance 1 = 1 + 0 is not a term). The division by 2 is exact.
* "2671 is the largest such integer" is stated with `IsGreatest`: 2671 cannot be written in this
  form, and every larger integer can (which also gives the finiteness).
-/

namespace OMA.S_oeis_a373421

/-- `n` is a practical number: every `m <= n` is a sum of distinct divisors of `n`. -/
def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, m ≤ n → ∃ s ⊆ n.divisors, ∑ i ∈ s, i = m

/-- The `k`-th pentagonal number. -/
def polygonal (k : ℕ) : ℕ := k * (3 * k - 1) / 2

/-- `n` is a practical number plus a pentagonal number. -/
def IsRepresentable (n : ℕ) : Prop :=
  ∃ p k : ℕ, IsPractical p ∧ p + polygonal k = n

/-- Somu and Tran's conjecture on A373421: 2671 is the largest positive integer that is not a
practical number plus a pentagonal number. -/
theorem main : IsGreatest {n : ℕ | 0 < n ∧ ¬ IsRepresentable n} 2671 := by
  sorry

end OMA.S_oeis_a373421


end

-- BEGIN oeis-a373421.R1
section

namespace OMA.R_oeis_a373421_R1

open OMA.S_oeis_a373421

/-- The published extreme candidate is itself an exception. -/
def H1 : Prop := ¬ IsRepresentable 2671

/-- Every integer beyond the candidate has a representation. -/
def H2 : Prop := ∀ n : ℕ, 2671 < n → IsRepresentable n
end OMA.R_oeis_a373421_R1
end
-- STEP oeis-a373421.R1.H1
example : OMA.R_oeis_a373421_R1.H1 := by
  unfold OMA.R_oeis_a373421_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a373421.R1.H1
-- END oeis-a373421.R1

-- BEGIN oeis-a373421.R1.H2.R1
section

/-!
# A373421, step `R1.H2`: a finite range and the tail

Step `oeis-a373421.R1.H2` says that every `n > 2671` is a practical number plus a pentagonal
number. This reduction splits it at `98000`:

* `H1`, a finite range: every `n` with `2671 < n ≤ 98000` is representable. A kernel-checked
  proof is ready (sent as step `oeis-a373421.R1.H2.R1.H1` once this file is merged). Almost every
  such `n` is `P_k + 2^a 3^b t` with `t ≤ σ(2^a 3^b) + 1`, which is practical by Margenstern's
  lemma (if `m` is practical and `t ≤ σ(m) + 1` then `m t` is practical); a certificate lists one
  such decomposition per `n`, and the 25 remaining `n` use longer Stewart chains.
* `H2`, the open tail: every `n > 98000` is representable. Somu and Tran (2024) checked this
  numerically up to `10^8`; no proof is known.
-/

namespace OMA.R_oeis_a373421_R1_H2_R1

open OMA.S_oeis_a373421

/-- Every integer in `(2671, 98000]` is a practical number plus a pentagonal number. -/
def H1 : Prop := ∀ n : ℕ, 2671 < n → n ≤ 98000 → IsRepresentable n

/-- Every integer above `98000` is a practical number plus a pentagonal number. -/
def H2 : Prop := ∀ n : ℕ, 98000 < n → IsRepresentable n
end OMA.R_oeis_a373421_R1_H2_R1
end
-- STEP oeis-a373421.R1.H2.R1.H1
example : OMA.R_oeis_a373421_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a373421_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a373421.R1.H2.R1.H1
-- END oeis-a373421.R1.H2.R1

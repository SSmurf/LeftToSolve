import Mathlib
import FormalConjectures.ErdosProblems.«1053»
import FormalConjectures.ErdosProblems.«1056»
import FormalConjectures.ErdosProblems.«1057»
import FormalConjectures.ErdosProblems.«1061»
import FormalConjectures.ErdosProblems.«1062»
set_option maxHeartbeats 40000

-- BEGIN Erdos1053.erdos_1053.R1
section

-- Reduction Erdos1053.erdos_1053.R1 of Erdős Problem 1053
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Double-Exponential Reduction of Erdős Problem 1053

Reduces Erdős Problem 1053 (`(σ 1 n : ℝ) / n =o[atTop ⊓ 𝓟 {n | ∃ k, IsPerfectFor n 1 k}] log log n`)
into two exact, lossless components:
1. `H1`: **Double-Log Inversion, `IsPerfectFor` Unfolding & Infimum-Filter Bridge** — unfolds
   `Nat.IsPerfectFor n 1 k` (`0 < n ∧ σ 1 n = k * n`), cancels `n` in `(σ 1 n : ℝ) / n = k`,
   inverts the pure-`ℕ` double-exponential bound `2 ^ (2 ^ (C * k)) ≤ n` via two applications of
   `Real.log_le_log`, and concludes the `IsLittleO` bound along `atTop ⊓ 𝓟 ...`.
2. `H2`: **Pure-`ℕ` Double-Exponential Multiperfect Lower-Bound Core** — eliminates `ℝ`, `Real.log`,
   `IsLittleO`, `Filter.inf`, `Filter.principal`, and `Nat.IsPerfectFor`: for every `C ≥ 1`, there
   exists `N` such that every `k`-perfect `n ≥ N` (`0 < n ∧ σ 1 n = k * n`) satisfies
   `2 ^ (2 ^ (C * k)) ≤ n`.
-/

namespace OMA.R_Erdos1053_erdos_1053_R1

open ArithmeticFunction Filter
open scoped ArithmeticFunction.sigma Classical

/-- Double-log inversion, `IsPerfectFor` unfolding, and infimum-filter bridge: pure-`ℕ`
double-exponential lower bounds `2 ^ (2 ^ (C * k)) ≤ n` on `k`-perfect numbers imply
`Erdos1053.erdos_1053`. -/
def H1 : Prop :=
  (∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 0 < n → σ 1 n = k * n →
    2 ^ (2 ^ (C * k)) ≤ n) →
  (fun n : ℕ => (σ 1 n : ℝ) / (n : ℝ)) =o[atTop ⊓ 𝓟 {n : ℕ | ∃ k, Nat.IsPerfectFor n 1 k}]
    (fun n : ℕ => Real.log (Real.log (n : ℝ)))

/-- Pure-`ℕ` double-exponential multiperfect lower-bound core: for every `C ≥ 1`, there exists `N`
such that every `n ≥ N` with `0 < n` and `σ 1 n = k * n` satisfies `2 ^ (2 ^ (C * k)) ≤ n`. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 0 < n → σ 1 n = k * n →
    2 ^ (2 ^ (C * k)) ≤ n
end OMA.R_Erdos1053_erdos_1053_R1
end
-- STEP Erdos1053.erdos_1053.R1.H1
example : OMA.R_Erdos1053_erdos_1053_R1.H1 := by
  unfold OMA.R_Erdos1053_erdos_1053_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1053.erdos_1053.R1.H1
-- END Erdos1053.erdos_1053.R1

-- ANC R Erdos1053.erdos_1053.variants.guy.R1
section

/-!
For k ≥ 3 a k-perfect integer has a repeated prime factor. If both k and
the integer are odd, all prime exponents are even. These restrictions
give three disjoint finiteness problems.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1

/-- Even multiperfect numbers with a repeated prime factor. -/
def H1 : Prop :=
  ∀ k ≥ 3, {n : ℕ | Nat.IsPerfectFor n 1 k ∧ Even n ∧ ¬ Squarefree n}.Finite

/-- Odd multiperfect numbers of even multiplicity. -/
def H2 : Prop :=
  ∀ k ≥ 3, Even k →
    {n : ℕ | Nat.IsPerfectFor n 1 k ∧ Odd n ∧ ¬ Squarefree n}.Finite

/-- Odd multiperfect numbers of odd multiplicity are squares. -/
def H3 : Prop :=
  ∀ k ≥ 3, Odd k →
    {n : ℕ | Nat.IsPerfectFor n 1 k ∧ Odd n ∧ IsSquare n}.Finite

section Proof

private theorem perfect_eq {n k : ℕ} (h : Nat.IsPerfectFor n 1 k) : σ 1 n = k*n := by
  simpa [Nat.IsPerfectFor] using h.2

private theorem squarefree_perfect_divides_six {n k : ℕ}
    (h : Nat.IsPerfectFor n 1 k) (hs : Squarefree n) : n ∣ 6 := by
  classical
  have hn : n ≠ 0 := h.1.ne'
  have hSigma : σ 1 n = ∏ p ∈ n.primeFactors, (p+1) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    apply prod_congr rfl
    intro p hp
    have hPrime := Nat.prime_of_mem_primeFactors hp
    have hDvd := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.factorization_eq_one_of_squarefree hs hPrime hDvd]
    simp [Finset.sum_range_succ,add_comm]
  suffices hSubset : n.primeFactors ⊆ (6:ℕ).primeFactors by
    have hh := (Nat.prod_primeFactors_dvd_iff (by decide : (6:ℕ) ≠ 0)).mpr hSubset
    rwa [Nat.prod_primeFactors_of_squarefree hs] at hh
  by_cases hEmpty : n.primeFactors = ∅
  · intro r hr
    rw [hEmpty] at hr
    exact (notMem_empty r hr).elim
  have hS : n.primeFactors.Nonempty := nonempty_iff_ne_empty.mpr hEmpty
  let p := n.primeFactors.max' hS
  have hp : p ∈ n.primeFactors := max'_mem _ _
  have hpP := Nat.prime_of_mem_primeFactors hp
  have hpS : p ∣ σ 1 n := by
    rw [perfect_eq h]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
  rw [hSigma] at hpS
  obtain ⟨q,hq,hD⟩ := (hpP.prime.dvd_finsetProd_iff (fun q => q+1)).mp hpS
  have hqP := Nat.prime_of_mem_primeFactors hq
  have hqp : q ≤ p := le_max' _ _ hq
  obtain ⟨j,hj⟩ := hD
  have hjPos : 0 < j := by
    by_contra! hn
    simp [show j = 0 by omega] at hj
  have hStep : j = 1 := by
    by_contra hne
    have hTwo : 2*p ≤ p*j := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left p (show 2 ≤ j by omega)
    have := hpP.two_le
    omega
  have heq : q+1 = p := by simpa [hStep] using hj
  have hq2 : q = 2 := by
    apply hqP.even_iff.mp
    have hqle := hqP.two_le
    have hp2 : p ≠ 2 := by omega
    simpa [show p-1=q by omega] using hpP.even_sub_one hp2
  have hp3 : p = 3 := by omega
  intro r hr
  have hrp : r ≤ p := le_max' _ _ hr
  have hr2 := (Nat.prime_of_mem_primeFactors hr).two_le
  have hr' : r = 2 ∨ r = 3 := by omega
  rcases hr' with rfl|rfl
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by decide,by decide⟩
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,by decide,by decide⟩

theorem not_squarefree_of_three_perfect {n k : ℕ}
    (h : Nat.IsPerfectFor n 1 k) (hk : 3 ≤ k) : ¬ Squarefree n := by
  intro hs
  have hn : n ≤ 6 := Nat.le_of_dvd (by decide) (squarefree_perfect_divides_six h hs)
  have hFinite : ∀ t : Fin 7, σ 1 t.val ≤ 2*t.val := by decide +kernel
  have hLow := hFinite ⟨n,by omega⟩
  rw [perfect_eq h] at hLow
  have hTwo : 2*n < k*n := Nat.mul_lt_mul_of_pos_right (by omega) h.1
  exact (not_lt_of_ge hLow) hTwo

private theorem odd_prime_power_sum_mod_two {p : ℕ} (hp : p%2=1) :
    ∀ t : ℕ, (∑ i ∈ range t, p^i)%2 = t%2 := by
  have hPow (i : ℕ) : p^i%2=1 := by
    rw [Nat.pow_mod, hp, one_pow]
    decide
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.add_mod, hPow,ih]
    omega

theorem square_of_odd_perfect {n k : ℕ}
    (h : Nat.IsPerfectFor n 1 k) (hn : Odd n) (hk : Odd k) : IsSquare n := by
  classical
  have hSigOdd : Odd (σ 1 n) := (perfect_eq h).symm ▸ hk.mul hn
  have hSigma :
      σ 1 n = ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1), p^i := by
    simpa using sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) h.1.ne'
  have hExpo (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p % 2 = 0 := by
    have hpOdd : p%2=1 := by
      have hpD := Nat.dvd_of_mem_primeFactors hp
      have hnn : ¬2 ∣ n := by obtain ⟨t,ht⟩ := hn; omega
      have hp2 : ¬2 ∣ p := fun hh => hnn (hh.trans hpD)
      omega
    by_contra he
    have hSumEven : 2 ∣ ∑ i ∈ range (n.factorization p+1), p^i := by
      have hMod := odd_prime_power_sum_mod_two hpOdd (n.factorization p+1)
      omega
    have hProd : 2 ∣ σ 1 n := by
      rw [hSigma]
      exact hSumEven.trans (dvd_prod_of_mem _ hp)
    obtain ⟨t,ht⟩ := hSigOdd
    omega
  let m := ∏ p ∈ n.primeFactors, p^(n.factorization p/2)
  refine ⟨m,?_⟩
  have hProd : ∏ p ∈ n.primeFactors, p^(n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self h.1.ne'
  calc
    n = ∏ p ∈ n.primeFactors, p^(n.factorization p) := hProd.symm
    _ = ∏ p ∈ n.primeFactors, (p^(n.factorization p/2))^2 := by
      apply prod_congr rfl
      intro p hp
      rw [← pow_mul]
      congr 1
      have := hExpo p hp
      omega
    _ = m*m := by rw [Finset.prod_pow]; exact pow_two m
end Proof
end OMA.R_Erdos1053_erdos_1053_variants_guy_R1
end

-- BEGIN Erdos1053.erdos_1053.variants.guy.R1.H2.R1
section

-- Reduction Erdos1053.erdos_1053.variants.guy.R1.H2.R1 of step Erdos1053.erdos_1053.variants.guy.R1.H2
-- Credit: @Ciphore

/-!
# Split odd multiperfect numbers by the number of distinct prime factors

For fixed `k` the abundancy identity is a multiplicative constraint on the prime-power
factorization of `n`.  It is therefore natural to separate two independent inputs: finiteness
when the number of distinct prime factors is bounded, and a uniform bound on that number over
all odd non-squarefree multiperfect numbers of even multiplicity.  Neither hypothesis is a
restatement of the target: the first is a fixed-width Diophantine exponential problem, while
the second is the missing width estimate.
-/

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R1

private def S (k : ℕ) : Set ℕ :=
  {n : ℕ | Nat.IsPerfectFor n 1 k ∧ Odd n ∧ ¬ Squarefree n}

/-- Finiteness with any prescribed bound on the number of distinct prime factors. -/
def H1 : Prop :=
  ∀ r k : ℕ, 3 ≤ k → Even k → {n ∈ S k | n.primeFactors.card ≤ r}.Finite

/-- A uniform width bound for odd non-squarefree multiperfect numbers of even multiplicity. -/
def H2 : Prop :=
  ∃ r : ℕ, ∀ k : ℕ, 3 ≤ k → Even k → ∀ n ∈ S k, n.primeFactors.card ≤ r
end OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R1
end
-- STEP Erdos1053.erdos_1053.variants.guy.R1.H2.R1.H1
example : OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1053.erdos_1053.variants.guy.R1.H2.R1.H1
-- END Erdos1053.erdos_1053.variants.guy.R1.H2.R1

-- BEGIN Erdos1056.erdos_1056.R1
section

-- Credit: @PetrouilFan
-- Reduction of Erdős 1056.  The small cases k = 2 and k = 3 are finite explicit
-- witnesses, already proved upstream as variants.k2 and variants.k3.  The remaining
-- hypothesis is the genuinely open construction for every k >= 4.

namespace OMA.R_Erdos1056_erdos_1056_R1

open Erdos1056
open Nat

-- k = 2: explicit finite witness.
def H1 : Prop :=
  ∃ (p : ℕ) (_ : p.Prime) (b : Fin (2 + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

-- k = 3: explicit finite witness.
def H2 : Prop :=
  ∃ (p : ℕ) (_ : p.Prime) (b : Fin (3 + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

-- The genuinely open regime: all k >= 4.
def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b
end OMA.R_Erdos1056_erdos_1056_R1
end
-- STEP Erdos1056.erdos_1056.R1.H1
example : OMA.R_Erdos1056_erdos_1056_R1.H1 := by
  unfold OMA.R_Erdos1056_erdos_1056_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1056.erdos_1056.R1.H1
-- STEP Erdos1056.erdos_1056.R1.H2
example : OMA.R_Erdos1056_erdos_1056_R1.H2 := by
  unfold OMA.R_Erdos1056_erdos_1056_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1056.erdos_1056.R1.H2
-- END Erdos1056.erdos_1056.R1

-- BEGIN Erdos1056.erdos_1056.R1.H3.R1
section

-- Reduction Erdos1056.erdos_1056.R1.H3.R1 of step Erdos1056.erdos_1056.R1.H3
-- Credit: @sntntHb

/-!
Split of the open regime k >= 4 of Erdős 1056 into a finite computational part and the rest.

The product of the integers in [a, b) (with 1 <= a <= b <= p - 1) is (b - 1)! / (a - 1)! mod p,
so k consecutive intervals with all products congruent to 1 mod p are the same as k + 1
boundaries b_0 < ... < b_k in [1, p - 1] with all (b_i - 1)! congruent mod p. A computer search
over primes (smallest prime for each k) found such boundary sets:

* p = 17:    1, 2, 6, 12, 16                      (k = 4)
* p = 23:    1, 2, 5, 9, 12, 22                   (k = 5)
* p = 71:    8, 10, 20, 52, 62, 64, 71            (k = 6)
* p = 599:   29, 51, 123, 184, 251, 290, 501, 540, 556            (k = 7, 8)
* p = 3011:  1, 2, 612, 724, 750, 806, 2206, 2262, 2288, 2400, 3010 (k = 9, 10)
* p = 52163: 1, 2, 3925, 7292, 7428, 18520, 24932, 26082, 27232, 33644, 44736, 44872, 52162
  (k = 11, 12; every prefix also works, so this one prime covers 4 <= k <= 12)

and no prime p < 600000 has 14 equal factorial residues (k = 13). So:

* H1: the cases 4 <= k <= 12, settled by the explicit witness above (a kernel computation of
  about 52000 modular multiplications; the step proof will be submitted separately).
* H2: the remaining open cases k >= 13, where no witness is known to us.
-/

namespace OMA.R_Erdos1056_erdos_1056_R1_H3_R1

open Erdos1056

/-- The finite range 4 <= k <= 12: explicit witnesses exist (p = 52163 works for all of them). -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 12 →
    ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

/-- The open range k >= 13. -/
def H2 : Prop :=
  ∀ k : ℕ, 13 ≤ k →
    ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b
end OMA.R_Erdos1056_erdos_1056_R1_H3_R1
end
-- STEP Erdos1056.erdos_1056.R1.H3.R1.H1
example : OMA.R_Erdos1056_erdos_1056_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos1056_erdos_1056_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1056.erdos_1056.R1.H3.R1.H1
-- END Erdos1056.erdos_1056.R1.H3.R1

-- BEGIN Erdos1057.erdos_1057.R1
section

-- Reduction Erdos1057.erdos_1057.R1 of Erdős Problem 1057
-- Credit: @Oceanswave

/-!
# Upper-Bound Elimination & Pure-`ℕ` Dyadic Lower-Bound Reduction of Erdős Problem 1057

Reduces Erdős Problem 1057 (`Tendsto (fun x => Real.log (carmichaelCounting x) / Real.log x) atTop (𝓝 1)`)
into two exact, lossless components:
1. `H1`: **Trivial Upper-Bound (`C(x) ≤ x + 1`), Dyadic Monotonicity & Log-Ratio Bridge** — proves
   the complete upper bound `carmichaelCounting x ≤ x + 1 → log(C(x)) / log x ≤ 1 + log 2 / log x → 1`
   directly, and lifts a pure-`ℕ` one-sided dyadic lower bound
   `2 ^ (m * (K - 1)) ≤ ((Iic (2 ^ m)).filter IsCarmichael).card ^ K` into full convergence
   `log(C(x)) / log x → 1` over `x : ℝ`.
2. `H2`: **Pure-`ℕ` Dyadic Carmichael Power-Lower-Bound Core** — eliminates `ℝ`, `Real.log`,
   `Set.ncard`, `Tendsto`, and the upper bound completely: for every `K ≥ 1`, eventually in `m`,
   `2 ^ (m * (K - 1)) ≤ ((Finset.Iic (2 ^ m)).filter IsCarmichael).card ^ K`.
-/

namespace OMA.R_Erdos1057_erdos_1057_R1

open Nat Real Filter Set
open scoped Topology Classical

/-- Trivial upper-bound (`C(x) ≤ x + 1`), dyadic monotonicity, and log-ratio bridge: pure-`ℕ`
dyadic lower bounds on Carmichael numbers up to `2 ^ m` imply `Erdos1057.erdos_1057`. -/
def H1 : Prop :=
  (∀ K : ℕ, 1 ≤ K → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    2 ^ (m * (K - 1)) ≤
      (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K) →
  Tendsto (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x) atTop (𝓝 1)

/-- Pure-`ℕ` dyadic Carmichael power-lower-bound core: for every `K ≥ 1`, for all sufficiently
large `m`, `2 ^ (m * (K - 1)) ≤ (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K`. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    2 ^ (m * (K - 1)) ≤
      (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K
end OMA.R_Erdos1057_erdos_1057_R1
end
-- STEP Erdos1057.erdos_1057.R1.H1
example : OMA.R_Erdos1057_erdos_1057_R1.H1 := by
  unfold OMA.R_Erdos1057_erdos_1057_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1057.erdos_1057.R1.H1
-- END Erdos1057.erdos_1057.R1

-- BEGIN Erdos1057.erdos_1057.variants.agp_infinite.R1
section

-- Reduction Erdos1057.erdos_1057.variants.agp_infinite.R1
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Follows the proof of Alford, Granville and Pomerance (Ann. of Math. 1994); no new result is claimed.

/-!
# Infinitely many Carmichael numbers, after Alford–Granville–Pomerance

The AGP argument has three independent ingredients.

* `H1` (combinatorial group theory, van Emde Boas–Kruyswijk 1969, Meshulam 1990):
  in a finite abelian group `G` of exponent `m`, any sequence of length at least
  `m * (1 + log (|G| / m))` has a nonempty subsequence with product `1`.
* `H2` (analytic, AGP Sections 3–4, built on Prachar's theorem and a Bombieri–Vinogradov
  type estimate): for arbitrarily large `L` there is `k` coprime to `L` and a set of
  primes `p = d k + 1` with `d ∣ L`, `p ∤ k L`, `L ∤ p - 1`, whose size exceeds the
  bound of `H1` for `G = (ZMod L)ˣ`.
* `H3` (Korselt's criterion, easy direction): a squarefree composite `n` such that
  `p - 1 ∣ n - 1` for every prime `p ∣ n` is a Carmichael number.

Assembly (proved below): `H1` applied to the residues of the primes of `H2` gives a
nonempty subset whose product `n` is `1 mod L`; it is also `1 mod k`, hence `1 mod k L`,
so every `p - 1 ∣ k L ∣ n - 1`. A single prime cannot be `1 mod L`, so `n` is composite,
and `n ≡ 1 mod L` forces `n > L`. Hence Carmichael numbers are unbounded, so `C(x) → ∞`.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1

open Finset

/-- van Emde Boas–Kruyswijk / Meshulam bound on the Davenport constant. -/
def H1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G] (T : Finset ℕ) (g : ℕ → G),
    (Monoid.exponent G : ℝ) * (1 + Real.log ((Nat.card G : ℝ) / (Monoid.exponent G : ℝ)))
      ≤ (T.card : ℝ) →
    ∃ I ⊆ T, I.Nonempty ∧ ∏ i ∈ I, g i = 1

/-- The AGP prime-production theorem (AGP 1994, Theorem 4.1 with the choice of `L` in
Section 3): many primes `p` with `k ∣ p - 1 ∣ k L`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ k L : ℕ, M < L ∧ Nat.Coprime k L ∧ ∃ T : Finset ℕ,
    (∀ p ∈ T, p.Prime ∧ ¬ p ∣ k * L ∧ k ∣ p - 1 ∧ (p - 1) ∣ k * L ∧ ¬ L ∣ p - 1) ∧
    (Monoid.exponent (ZMod L)ˣ : ℝ) *
        (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ)))
      ≤ (T.card : ℝ)

/-- Korselt's criterion (sufficiency). -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n →
    (∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1)) → IsCarmichael n

/-- A prime dividing a product of primes is one of them. -/
lemma mem_of_prime_dvd_prod {I : Finset ℕ} (hI : ∀ q ∈ I, q.Prime) {p : ℕ} (hp : p.Prime)
    (h : p ∣ ∏ q ∈ I, q) : p ∈ I := by
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => q)).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hI q hq)).1 hpq]

/-- A product of distinct primes is squarefree. -/
lemma squarefree_prod_primes {I : Finset ℕ} (hI : ∀ q ∈ I, q.Prime) :
    Squarefree (∏ q ∈ I, q) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpI : p ∈ I := mem_of_prime_dvd_prod hI hp (dvd_trans (Dvd.intro p rfl) hpp)
  rw [← Finset.mul_prod_erase I (fun q => q) hpI] at hpp
  have h2 : p ∣ ∏ q ∈ I.erase p, q :=
    Nat.dvd_of_mul_dvd_mul_left hp.pos hpp
  have := mem_of_prime_dvd_prod (fun q hq => hI q (Finset.mem_of_mem_erase hq)) hp h2
  simp at this

/-- The core of the AGP argument: Carmichael numbers are unbounded. -/
lemma exists_carmichael_gt (h1 : H1) (h2 : H2) (h3 : H3) (M : ℕ) :
    ∃ n, M < n ∧ IsCarmichael n := by
  obtain ⟨k, L, hML, hkL, T, hT, hcard⟩ := h2 M
  have : NeZero L := ⟨by omega⟩
  have hcop : ∀ p ∈ T, Nat.Coprime p L := by
    intro p hp
    obtain ⟨hpp, hndvd, -⟩ := hT p hp
    exact (Nat.Coprime.coprime_dvd_right (Dvd.intro_left k rfl)
      ((Nat.Prime.coprime_iff_not_dvd hpp).2 hndvd))
  classical
  let g : ℕ → (ZMod L)ˣ := fun p =>
    if h : Nat.Coprime p L then ZMod.unitOfCoprime p h else 1
  obtain ⟨I, hIT, hIne, hprod⟩ := h1 (ZMod L)ˣ T g hcard
  have hIprime : ∀ q ∈ I, q.Prime := fun q hq => (hT q (hIT hq)).1
  set n := ∏ q ∈ I, q with hn
  -- `n ≡ 1 [MOD L]`
  have hnL : n ≡ 1 [MOD L] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have : ((∏ q ∈ I, g q : (ZMod L)ˣ) : ZMod L) = 1 := by rw [hprod]; rfl
    rw [Units.coe_prod] at this
    rw [hn, Nat.cast_prod, Nat.cast_one, ← this]
    refine Finset.prod_congr rfl fun q hq => ?_
    simp only [g, dif_pos (hcop q (hIT hq)), ZMod.coe_unitOfCoprime]
  -- `n ≡ 1 [MOD k]`
  have hnk : n ≡ 1 [MOD k] := by
    rw [← ZMod.natCast_eq_natCast_iff, hn, Nat.cast_prod, Nat.cast_one]
    refine Finset.prod_eq_one fun q hq => ?_
    obtain ⟨hqp, -, hkq, -⟩ := hT q (hIT hq)
    have h1q : 1 ≤ q := hqp.one_lt.le
    have : ((q - 1 : ℕ) : ZMod k) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hkq
    rw [Nat.cast_sub h1q, Nat.cast_one, sub_eq_zero] at this
    exact this
  have hnkL : n ≡ 1 [MOD k * L] := (Nat.modEq_and_modEq_iff_modEq_mul hkL).1 ⟨hnk, hnL⟩
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2
    (Finset.prod_ne_zero_iff.2 fun q hq => (hIprime q hq).ne_zero)
  have hdvd : k * L ∣ n - 1 := (Nat.modEq_iff_dvd' hn1).1 hnkL.symm
  have hdvdL : L ∣ n - 1 := (Nat.modEq_iff_dvd' hn1).1 hnL.symm
  -- `I` has two distinct elements
  obtain ⟨p, hpI⟩ := hIne
  have hnot_single : ∃ q ∈ I, q ≠ p := by
    by_contra hcon
    push_neg at hcon
    have hIeq : I = {p} := by
      ext q; constructor
      · intro hq; simp [hcon q hq]
      · intro hq; rw [Finset.mem_singleton] at hq; rw [hq]; exact hpI
    have : n = p := by rw [hn, hIeq, Finset.prod_singleton]
    exact (hT p (hIT hpI)).2.2.2.2 (this ▸ hdvdL)
  obtain ⟨q, hqI, hqp⟩ := hnot_single
  have hpn : p ∣ n := Finset.dvd_prod_of_mem _ hpI
  have hqn : q ∣ n := Finset.dvd_prod_of_mem _ hqI
  have hp1 : 1 < p := (hIprime p hpI).one_lt
  have hnpos : 0 < n := hn1
  have hn_gt : 1 < n := lt_of_lt_of_le hp1 (Nat.le_of_dvd hnpos hpn)
  have hnotprime : ¬ n.Prime := by
    intro hnp
    have e1 := (Nat.prime_dvd_prime_iff_eq (hIprime p hpI) hnp).1 hpn
    have e2 := (Nat.prime_dvd_prime_iff_eq (hIprime q hqI) hnp).1 hqn
    exact hqp (e2.trans e1.symm)
  refine ⟨n, ?_, h3 n hn_gt hnotprime (squarefree_prod_primes hIprime) ?_⟩
  · have hpos : 0 < n - 1 := by omega
    have := Nat.le_of_dvd hpos hdvdL
    omega
  · intro r hr hrn
    have hrI := mem_of_prime_dvd_prod hIprime hr hrn
    exact dvd_trans (hT r (hIT hrI)).2.2.2.1 hdvd
end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1
end
-- STEP Erdos1057.erdos_1057.variants.agp_infinite.R1.H1
example : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1.H1 := by
  unfold OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1057.erdos_1057.variants.agp_infinite.R1.H1
-- STEP Erdos1057.erdos_1057.variants.agp_infinite.R1.H3
example : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1.H3 := by
  unfold OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1057.erdos_1057.variants.agp_infinite.R1.H3
-- END Erdos1057.erdos_1057.variants.agp_infinite.R1

-- BEGIN Erdos1057.erdos_1057.variants.agp_infinite.R2
section

-- Reduction Erdos1057.erdos_1057.variants.agp_infinite.R2
-- Source: W. R. Alford, A. Granville and C. Pomerance, There are infinitely many Carmichael
-- numbers, Ann. of Math. 139 (1994), 703-722, Section 4 and Proposition 1.2.
-- Credit: @LordMike. The hypotheses, the helper lemmas and the counting argument are those of
-- the merged reduction Erdos1057.erdos_1057.variants.agp_lower_bound.R1 by @ZedingZhang.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Infinitely many Carmichael numbers from the quantitative AGP reservoir

Alford, Granville and Pomerance prove more than infinitude: `C(x) > x ^ (2 / 7)` for large `x`,
and `x ^ (2 / 7)` tends to infinity. So the infinitude of Carmichael numbers follows from the
two hypotheses of the merged reduction `Erdos1057.erdos_1057.variants.agp_lower_bound.R1`, which
are repeated here character for character. One proof of each closes both problems, and `H2` is
already proved upstream.

* `H1` (deep; AGP Section 4, built on Prachar's theorem, a Bombieri–Vinogradov type estimate with
  exceptional moduli, Friedlander's smooth shifted primes and the van Emde Boas–Kruyswijk
  theorem): for all large `X` there is a reservoir `P` of primes `p ≤ b` with `p - 1 ∣ M`, such
  that every subset of more than `n` of them has a nonempty subproduct `≡ 1 mod M`, with
  `b ^ t ≤ X` and `X ^ (2 / 7) * choose |P| n < choose |P| t`.
* `H2` (elementary; AGP Proposition 1.2): the subset count
  `choose |P| t ≤ #{I ⊆ P : t - n ≤ |I| ≤ t, ∏ I ≡ 1 mod M} * choose |P| n`.

The lemma `lower_bound` is the assembly of that reduction (every counted subset is a different
Carmichael number up to `X`, by Fermat at each prime factor), and `main` adds that
`x ^ (2 / 7) → ∞`.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R2

open Finset Filter
open scoped Classical

/-- The quantitative prime reservoir and the product-one threshold from AGP Section 4. -/
def H1 : Prop :=
  ∀ᶠ X : ℝ in atTop, ∃ (M b n t : ℕ) (P : Finset ℕ),
    0 < b ∧ n+2 ≤ t ∧ t ≤ P.card ∧ ((b^t : ℕ) : ℝ) ≤ X ∧
    (∀ p ∈ P, p.Prime ∧ p ≤ b ∧ p-1 ∣ M) ∧
    (∀ S ⊆ P, n < S.card → ∃ I ⊆ S, I.Nonempty ∧ (∏ p ∈ I, p) ≡ 1 [MOD M]) ∧
    X^(2/7 : ℝ) * (P.card.choose n : ℝ) < (P.card.choose t : ℝ)

/-- Count distinct product-one subsets of length between t-n and t. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (M n t : ℕ), n ≤ t → t ≤ P.card →
    (∀ S ⊆ P, n < S.card → ∃ I ⊆ S, I.Nonempty ∧ (∏ p ∈ I, p) ≡ 1 [MOD M]) →
    P.card.choose t ≤
      (P.powerset.filter (fun I => t-n ≤ I.card ∧ I.card ≤ t ∧
        (∏ p ∈ I, p) ≡ 1 [MOD M])).card * P.card.choose n

lemma support {I : Finset ℕ} (prime : ∀ q ∈ I, q.Prime) {p : ℕ}
    (hp : p.Prime) (dvd : p ∣ ∏ q ∈ I, q) : p ∈ I := by
  obtain ⟨q, hq, pq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => q)).mp dvd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (prime q hq)).mp pq]

lemma products_injective {S T : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime) (ht : ∀ p ∈ T, p.Prime)
    (same : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  ext p
  constructor
  · intro hp
    exact support ht (hs p hp) (same ▸ Finset.dvd_prod_of_mem (fun q => q) hp)
  · intro hp
    exact support hs (ht p hp) (same.symm ▸ Finset.dvd_prod_of_mem (fun q => q) hp)

lemma product_carmichael {S : Finset ℕ} {M : ℕ} (two : 1 < S.card)
    (prime : ∀ p ∈ S, p.Prime) (divides : ∀ p ∈ S, p-1 ∣ M)
    (oneMod : (∏ p ∈ S, p) ≡ 1 [MOD M]) : IsCarmichael (∏ p ∈ S, p) := by
  let N := ∏ p ∈ S, p
  have pos : 0 < N := Finset.prod_pos (fun p hp => (prime p hp).pos)
  obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp two
  have dp : p ∣ N := Finset.dvd_prod_of_mem _ hp
  have dq : q ∣ N := Finset.dvd_prod_of_mem _ hq
  have big : 1 < N := (prime p hp).one_lt.trans_le (Nat.le_of_dvd pos dp)
  have composite : ¬ N.Prime := by
    intro hn
    exact ne (((Nat.prime_dvd_prime_iff_eq (prime p hp) hn).mp dp).trans
      ((Nat.prime_dvd_prime_iff_eq (prime q hq) hn).mp dq).symm)
  have modDvd : M ∣ N-1 := (Nat.modEq_iff_dvd' (show 1 ≤ N by omega)).mp oneMod.symm
  intro b hb cop
  refine ⟨?_, composite, big⟩
  unfold Nat.ProbablePrime
  apply Finset.prod_primes_dvd _ (fun r hr => (prime r hr).prime)
  intro r hr
  let : Fact r.Prime := ⟨prime r hr⟩
  have dr : r ∣ N := Finset.dvd_prod_of_mem _ hr
  have nz : (b : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact (prime r hr).not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd dr h)
  obtain ⟨j, hj⟩ := (divides r hr).trans modDvd
  change r ∣ b^(N-1)-1
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hb), Nat.cast_pow,
    hj, pow_mul, ZMod.pow_card_sub_one_eq_one nz, one_pow, Nat.cast_one, sub_self]

/-- The two hypotheses give `C(x) > x ^ (2 / 7)` for large `x`. This is the `main` of the
reduction `Erdos1057.erdos_1057.variants.agp_lower_bound.R1` by @ZedingZhang. -/
lemma lower_bound (source : H1) (count : H2) :
    ∀ᶠ x : ℝ in atTop, x ^ (2 / 7 : ℝ) < Erdos1057.carmichaelCounting x := by
  classical
  filter_upwards [source] with X hx
  obtain ⟨M,b,n,t,P,hb,ht,hr,cap,pr,reserve,ratio⟩ := hx
  let G := P.powerset.filter (fun I => t-n ≤ I.card ∧ I.card ≤ t ∧
    (∏ p ∈ I, p) ≡ 1 [MOD M])
  let val (I : Finset ℕ) := ∏ p ∈ I, p
  have info {I : Finset ℕ} (hi : I ∈ G) :
      I ⊆ P ∧ t-n ≤ I.card ∧ I.card ≤ t ∧ val I ≡ 1 [MOD M] := by
    obtain ⟨sub, h⟩ := Finset.mem_filter.mp hi
    exact ⟨Finset.mem_powerset.mp sub, h⟩
  have inj : Set.InjOn val (↑G : Set (Finset ℕ)) := by
    intro I hi J hj eqn
    exact products_injective (fun p hp => (pr p ((info hi).1 hp)).1)
      (fun p hp => (pr p ((info hj).1 hp)).1) eqn
  have inRange : (↑(G.image val) : Set ℕ) ⊆ {m : ℕ | IsCarmichael m ∧ (m:ℝ) ≤ X} := by
    intro m hm
    obtain ⟨I, hi, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨sub, lo, high, one⟩ := info hi
    refine ⟨product_carmichael (by omega) (fun p hp => (pr p (sub hp)).1)
      (fun p hp => (pr p (sub hp)).2.2) one, ?_⟩
    have lim : val I ≤ b^t := calc
      val I ≤ ∏ _p ∈ I, b := Finset.prod_le_prod' (fun p hp => (pr p (sub hp)).2.1)
      _ = b^I.card := by simp
      _ ≤ b^t := Nat.pow_le_pow_right hb high
    exact (show (val I:ℝ) ≤ (b^t:ℕ) by exact_mod_cast lim).trans cap
  have fin : {m : ℕ | IsCarmichael m ∧ (m:ℝ) ≤ X}.Finite :=
    (Set.finite_Iic ⌊X⌋₊).subset (fun m hm => Nat.le_floor hm.2)
  have cardBound := Set.ncard_le_ncard inRange fin
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn inj] at cardBound
  have comb : P.card.choose t ≤ G.card * P.card.choose n := count P M n t (by omega) hr reserve
  have scale : (0:ℝ) ≤ (P.card.choose n:ℝ) := Nat.cast_nonneg _
  have strict := ratio.trans_le (show (P.card.choose t:ℝ) ≤ (G.card:ℝ)*(P.card.choose n:ℝ)
    by exact_mod_cast comb)
  have many : X ^ (2/7:ℝ) < (G.card:ℝ) := by
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h scale)) strict
  exact many.trans_le (by unfold Erdos1057.carmichaelCounting; exact_mod_cast cardBound)
end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R2
end
-- STEP Erdos1057.erdos_1057.variants.agp_infinite.R2.H2
example : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R2.H2 := by
  unfold OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1057.erdos_1057.variants.agp_infinite.R2.H2
-- END Erdos1057.erdos_1057.variants.agp_infinite.R2

-- BEGIN Erdos1057.erdos_1057.variants.agp_lower_bound.R1
section

/-!
# Counting products in the Alford–Granville–Pomerance construction

Prime production and the group exponent estimate in Section 4 of Alford,
Granville and Pomerance, Annals of Mathematics 139 (1994), give a reservoir
of primes with a common multiple M of their predecessors. Every sufficiently
large subset has a nonempty subproduct equal to one modulo M. In the paper
M = kL. All reservoir primes are already one modulo k, and the group
argument is carried out modulo L, which is coprime to k.

The second hypothesis is the elementary subset-counting step in Proposition
1.2 of the published paper. A t-subset is the union of a maximal product-one
part and an n-subset. Counting those pairs gives the required binomial ratio.
The proof below converts every counted subset to a different Carmichael
number in the requested interval, using Fermat at each of its prime factors.
The prime-support and Fermat arguments follow the infinitude reduction by
@Dugongue and the proof of Korselt sufficiency by @ivillar. Credit: @ZedingZhang.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1

open Finset Filter
open scoped Classical

private lemma support {I : Finset ℕ} (prime : ∀ q ∈ I, q.Prime) {p : ℕ}
    (hp : p.Prime) (dvd : p ∣ ∏ q ∈ I, q) : p ∈ I := by
  obtain ⟨q, hq, pq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => q)).mp dvd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (prime q hq)).mp pq]

private lemma products_injective {S T : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime) (ht : ∀ p ∈ T, p.Prime)
    (same : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  ext p
  constructor
  · intro hp
    exact support ht (hs p hp) (same ▸ Finset.dvd_prod_of_mem (fun q => q) hp)
  · intro hp
    exact support hs (ht p hp) (same.symm ▸ Finset.dvd_prod_of_mem (fun q => q) hp)

private lemma product_carmichael {S : Finset ℕ} {M : ℕ} (two : 1 < S.card)
    (prime : ∀ p ∈ S, p.Prime) (divides : ∀ p ∈ S, p-1 ∣ M)
    (oneMod : (∏ p ∈ S, p) ≡ 1 [MOD M]) : IsCarmichael (∏ p ∈ S, p) := by
  let N := ∏ p ∈ S, p
  have pos : 0 < N := Finset.prod_pos (fun p hp => (prime p hp).pos)
  obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp two
  have dp : p ∣ N := Finset.dvd_prod_of_mem _ hp
  have dq : q ∣ N := Finset.dvd_prod_of_mem _ hq
  have big : 1 < N := (prime p hp).one_lt.trans_le (Nat.le_of_dvd pos dp)
  have composite : ¬ N.Prime := by
    intro hn
    exact ne (((Nat.prime_dvd_prime_iff_eq (prime p hp) hn).mp dp).trans
      ((Nat.prime_dvd_prime_iff_eq (prime q hq) hn).mp dq).symm)
  have modDvd : M ∣ N-1 := (Nat.modEq_iff_dvd' (show 1 ≤ N by omega)).mp oneMod.symm
  intro b hb cop
  refine ⟨?_, composite, big⟩
  unfold Nat.ProbablePrime
  apply Finset.prod_primes_dvd _ (fun r hr => (prime r hr).prime)
  intro r hr
  letI : Fact r.Prime := ⟨prime r hr⟩
  have dr : r ∣ N := Finset.dvd_prod_of_mem _ hr
  have nz : (b : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact (prime r hr).not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd dr h)
  obtain ⟨j, hj⟩ := (divides r hr).trans modDvd
  change r ∣ b^(N-1)-1
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hb), Nat.cast_pow,
    hj, pow_mul, ZMod.pow_card_sub_one_eq_one nz, one_pow, Nat.cast_one, sub_self]

/-- The quantitative prime reservoir and the product-one threshold from AGP Section 4. -/
def H1 : Prop :=
  ∀ᶠ X : ℝ in atTop, ∃ (M b n t : ℕ) (P : Finset ℕ),
    0 < b ∧ n+2 ≤ t ∧ t ≤ P.card ∧ ((b^t : ℕ) : ℝ) ≤ X ∧
    (∀ p ∈ P, p.Prime ∧ p ≤ b ∧ p-1 ∣ M) ∧
    (∀ S ⊆ P, n < S.card → ∃ I ⊆ S, I.Nonempty ∧ (∏ p ∈ I, p) ≡ 1 [MOD M]) ∧
    X^(2/7 : ℝ) * (P.card.choose n : ℝ) < (P.card.choose t : ℝ)

/-- Count distinct product-one subsets of length between t-n and t. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (M n t : ℕ), n ≤ t → t ≤ P.card →
    (∀ S ⊆ P, n < S.card → ∃ I ⊆ S, I.Nonempty ∧ (∏ p ∈ I, p) ≡ 1 [MOD M]) →
    P.card.choose t ≤
      (P.powerset.filter (fun I => t-n ≤ I.card ∧ I.card ≤ t ∧
        (∏ p ∈ I, p) ≡ 1 [MOD M])).card * P.card.choose n
end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1
end
-- STEP Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H2
example : OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1.H2 := by
  unfold OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H2
-- END Erdos1057.erdos_1057.variants.agp_lower_bound.R1

-- BEGIN Erdos1057.erdos_1057.variants.pomerance.R1
section

-- Reduction Erdos1057.erdos_1057.variants.pomerance.R1 of Erdős Problem 1057 — pomerance
-- Credit: @chris01-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write A(x) = log x * log log log x / log log x, so that L(x) = exp (A x) is the usual
-- function of Pomerance. The target says log (x / C(x)) / A(x) tends to 1. It is the
-- conjunction of two one-sided bounds of very different status.
--
-- H1 (known theorem): C(x) <= x / L(x)^(1 - eps) for every eps > 0 and all large x.
--   Pomerance, Selfridge and Wagstaff, The pseudoprimes to 25 * 10^9, Math. Comp. 35 (1980),
--   Theorem 6. This is the sharp form of the upper bound of Erdős; the variant upper_bound of
--   the same file only asks for some unspecified constant in place of 1 - eps.
--
-- H2 (open): C(x) >= x / L(x)^(1 + eps) for every eps > 0 and all large x.
--   This is the open core. It implies C(x) = x^(1 - o(1)), the main statement of Erdős
--   Problem 1057, while the best known lower bound is x^0.3389 (Lichtman 2022).

namespace OMA.R_Erdos1057_erdos_1057_variants_pomerance_R1

open Filter Topology

/-- Sharp upper bound (Pomerance, Selfridge and Wagstaff 1980). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    Erdos1057.carmichaelCounting x ≤
      x * Real.exp (-(1 - ε) *
        (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)))

/-- Matching lower bound (open: the heuristic of Pomerance). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    x * Real.exp (-(1 + ε) *
        (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) ≤
      Erdos1057.carmichaelCounting x
end OMA.R_Erdos1057_erdos_1057_variants_pomerance_R1
end
-- STEP Erdos1057.erdos_1057.variants.pomerance.R1.H1
example : OMA.R_Erdos1057_erdos_1057_variants_pomerance_R1.H1 := by
  unfold OMA.R_Erdos1057_erdos_1057_variants_pomerance_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1057.erdos_1057.variants.pomerance.R1.H1
-- END Erdos1057.erdos_1057.variants.pomerance.R1

-- BEGIN Erdos1061.erdos_1061.R1
section

/-!
# Frontier-reducer split of Erdos1061.erdos_1061 (template c)

H1 says the density S(x)/x of solutions to σ(a)+σ(b)=σ(a+b) converges (possibly to 0). H2 says the density is eventually bounded below by a positive constant (possibly oscillating). H1 allows limit 0, H2 allows no limit; together the limit L is at least c > 0 and S ~ L·x.
-/
namespace OMA.R_Erdos1061_erdos_1061_R1

open Filter Asymptotics Erdos1061


def H1 : Prop :=
  ∃ L : ℝ, Tendsto (fun x : ℝ => S x / x) atTop (nhds L)

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c ≤ S x / x
end OMA.R_Erdos1061_erdos_1061_R1
end
-- STEP Erdos1061.erdos_1061.R1.H2
example : OMA.R_Erdos1061_erdos_1061_R1.H2 := by
  unfold OMA.R_Erdos1061_erdos_1061_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1061.erdos_1061.R1.H2
-- END Erdos1061.erdos_1061.R1

-- BEGIN Erdos1062.erdos_1062.parts.ii.R1
section

-- Reduction Erdos1062.erdos_1062.parts.ii.R1 of Erdős Problem 1062 (Part ii)
-- Credit: @Oceanswave

/-!
# 1-Lipschitz Monotonicity & Quadratic-Subsequence Reduction of Erdős Problem 1062 (Part ii)

Reduces Erdős Problem 1062(ii) (`∃ l, Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 l) ∧ Irrational l`)
into two exact, lossless components:
1. `H1`: **1-Lipschitz Monotonicity & Quadratic-Subsequence Bridge** — proves
   `f n ≤ f (n + 1) ≤ f n + 1` for the extremal fork-free function `Erdos1062.f`, whence for every
   `k^2 ≤ n < (k + 1)^2` one has `f(k^2) / (k^2 + 2k) ≤ f(n) / n ≤ f(k^2) / k^2 + 2 / k`; thus
   convergence along the sparse quadratic subsequence `n = k^2` implies full convergence of `f n / n`.
2. `H2`: **Quadratic-Subsequence Limit & Irrationality Core** — existence of an irrational `l` with
   `Tendsto (fun k => (Erdos1062.f (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)) atTop (𝓝 l)`.
-/

namespace OMA.R_Erdos1062_erdos_1062_parts_ii_R1

open Filter
open scoped Topology Classical

/-- 1-Lipschitz monotonicity and quadratic-subsequence bridge: convergence of `f (k ^ 2) / k ^ 2`
to an irrational limit `l` implies `Erdos1062.erdos_1062.parts.ii`. -/
def H1 : Prop :=
  (∃ l : ℝ, Tendsto (fun k : ℕ => (Erdos1062.f (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)) atTop (𝓝 l) ∧
    Irrational l) →
  ∃ l : ℝ, Tendsto (fun n : ℕ => (Erdos1062.f n : ℝ) / (n : ℝ)) atTop (𝓝 l) ∧ Irrational l

/-- Quadratic-subsequence limit and irrationality core: there exists an irrational real number `l`
such that `Erdos1062.f (k ^ 2) / k ^ 2 → l` as `k → ∞`. -/
def H2 : Prop :=
  ∃ l : ℝ, Tendsto (fun k : ℕ => (Erdos1062.f (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)) atTop (𝓝 l) ∧
    Irrational l
end OMA.R_Erdos1062_erdos_1062_parts_ii_R1
end
-- STEP Erdos1062.erdos_1062.parts.ii.R1.H1
example : OMA.R_Erdos1062_erdos_1062_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos1062_erdos_1062_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1062.erdos_1062.parts.ii.R1.H1
-- END Erdos1062.erdos_1062.parts.ii.R1

-- BEGIN Erdos1062.erdos_1062.variants.lebensold_bounds.R1
section

-- Reduction Erdos1062.erdos_1062.variants.lebensold_bounds.R1 of Erdős Problem 1062 — lebensold bounds
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Lebensold's bounds on `f n`, split into the lower and the upper estimate

`f n` is the largest size of a fork-free subset of `{1, …, n}`.  Lebensold proved that for large `n`
the proportion `f n / n` is trapped in `[0.6725, 0.6736]`.

The two sides of that interval are produced by genuinely different arguments — a lower bound by
exhibiting a large fork-free set, an upper bound by bounding every such set — so the conjunction

`∀ᶠ n, 0.6725 * n ≤ f n ∧ f n ≤ 0.6736 * n`

is split into the two halves:

* `H1` is the lower estimate `0.6725 * n ≤ f n`,
* `H2` is the upper estimate `f n ≤ 0.6736 * n`.

Each is an eventual statement on its own, and together they give exactly the original conjunction.
-/

namespace OMA.R_Erdos1062_erdos_1062_variants_lebensold_bounds_R1

open Filter Erdos1062

/-- The lower estimate: eventually `0.6725 * n ≤ f n`. -/
def H1 : Prop :=
  ∀ᶠ n in atTop, (0.6725 : ℝ) * n ≤ f n

/-- The upper estimate: eventually `f n ≤ 0.6736 * n`. -/
def H2 : Prop :=
  ∀ᶠ n in atTop, f n ≤ (0.6736 : ℝ) * n
end OMA.R_Erdos1062_erdos_1062_variants_lebensold_bounds_R1
end
-- STEP Erdos1062.erdos_1062.variants.lebensold_bounds.R1.H1
example : OMA.R_Erdos1062_erdos_1062_variants_lebensold_bounds_R1.H1 := by
  unfold OMA.R_Erdos1062_erdos_1062_variants_lebensold_bounds_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1062.erdos_1062.variants.lebensold_bounds.R1.H1
-- STEP Erdos1062.erdos_1062.variants.lebensold_bounds.R1.H2
example : OMA.R_Erdos1062_erdos_1062_variants_lebensold_bounds_R1.H2 := by
  unfold OMA.R_Erdos1062_erdos_1062_variants_lebensold_bounds_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1062.erdos_1062.variants.lebensold_bounds.R1.H2
-- END Erdos1062.erdos_1062.variants.lebensold_bounds.R1

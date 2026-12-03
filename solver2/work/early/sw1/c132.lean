import Mathlib
set_option maxHeartbeats 40000

-- BEGIN mse-1595838.R1

namespace OMA.R_mse_1595838_R1

def H1 : Prop := ∀ n m : ℕ, 8 < n → n < m → n ∣ m →
    (Nat.fib n).totient ≠ (Nat.fib m).totient

def H2 : Prop := ∀ n m : ℕ, 8 < n → n < m → ¬ n ∣ m →
    (Nat.fib n).totient ≠ (Nat.fib m).totient
end OMA.R_mse_1595838_R1
-- STEP mse-1595838.R1.H1
example : OMA.R_mse_1595838_R1.H1 := by
  unfold OMA.R_mse_1595838_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1595838.R1.H1
-- END mse-1595838.R1

-- BEGIN mse-1595838.R1.H2.R1

/-! Fibonacci doubling and a prime-power bound for Euler's totient put every
possible collision in the short strip n < m ≤ 2n. -/
namespace OMA.R_mse_1595838_R1_H2_R1

def H1 : Prop := ∀ n m : ℕ, 8 < n → 2*n < m → (Nat.fib n).totient < (Nat.fib m).totient

def H2 : Prop := ∀ n m : ℕ, 8 < n → n < m → m ≤ 2*n → ¬ n ∣ m →
  (Nat.fib n).totient ≠ (Nat.fib m).totient
end OMA.R_mse_1595838_R1_H2_R1
-- STEP mse-1595838.R1.H2.R1.H1
example : OMA.R_mse_1595838_R1_H2_R1.H1 := by
  unfold OMA.R_mse_1595838_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1595838.R1.H2.R1.H1
-- END mse-1595838.R1.H2.R1

-- BEGIN mse-1688329.R1

-- Reduction mse-1688329.R1 of the Erdos-Gyarfas power-of-two cycle conjecture.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the classical dense case: under Dirac's condition 2 deg v >= n every graph with minimum
-- degree at least 3 has a 4-cycle (two non-adjacent vertices have at least two common neighbours
-- by inclusion-exclusion; a complete graph on at least 4 vertices has a 4-cycle outright).
-- H2 is the open rest: graphs with some vertex of degree below n / 2.

namespace OMA.R_mse_1688329_R1

open OMA.S_mse_1688329

/-- Dirac-dense graphs (`n ≤ 2 deg v` for every vertex) of minimum degree at least 3 contain a
cycle of length `4 = 2^2`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → (∀ v, Fintype.card V ≤ 2 * G.degree v) → HasPowerOfTwoCycle G

/-- The open core: minimum degree at least 3 and some vertex of degree below `n / 2`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → (∃ v, 2 * G.degree v < Fintype.card V) → HasPowerOfTwoCycle G
end OMA.R_mse_1688329_R1
-- STEP mse-1688329.R1.H1
example : OMA.R_mse_1688329_R1.H1 := by
  unfold OMA.R_mse_1688329_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1688329.R1.H1
-- END mse-1688329.R1

-- BEGIN mse-1688329.R1.H2.R1

/-! Count the non-backtracking two-edge walks out of a single vertex. More
than |V|-1 force two to land on the same vertex, producing a 4-cycle. -/
namespace OMA.R_mse_1688329_R1_H2_R1
open OMA.S_mse_1688329

def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V),
  Fintype.card V - 1 < ∑ u ∈ G.neighborFinset v, (G.degree u - 1) → HasPowerOfTwoCycle G

def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
  (∀ v, 3 ≤ G.degree v) → (∃ v, 2 * G.degree v < Fintype.card V) →
  (∀ v, ∑ u ∈ G.neighborFinset v, (G.degree u - 1) ≤ Fintype.card V - 1) → HasPowerOfTwoCycle G
end OMA.R_mse_1688329_R1_H2_R1
-- STEP mse-1688329.R1.H2.R1.H1
example : OMA.R_mse_1688329_R1_H2_R1.H1 := by
  unfold OMA.R_mse_1688329_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1688329.R1.H2.R1.H1
-- END mse-1688329.R1.H2.R1

-- BEGIN mse-1803721.R1.H2.R1

/-! Divide away a full prime power in the exponent. If n = m p^(e+1), a
putative solution forces both p | F(m) and p² | F(mp), independently of e.
Here F(t) = 3^t+2^t+1. This in particular excludes n=3p^a for p≥128. -/
namespace OMA.R_mse_1803721_R1_H2_R1


def H1 : Prop := ∀ p m e : ℕ, p.Prime → 5 ≤ p →
  (m*p^(e+1))^2 ∣ (3^(m*p^(e+1)) + 2^(m*p^(e+1)) + 1 : ℕ) → p ∣ (3^m + 2^m + 1 : ℕ) ∧ p^2 ∣ (3^(m*p) + 2^(m*p) + 1 : ℕ)

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬9 ∣ n → ¬IsPrimePow n →
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < 128 → ¬p ∣ n) →
  (∀ p m e : ℕ, p.Prime → 128 ≤ p → n = m*p^(e+1) → 4 < m ∧ p ∣ (3^m + 2^m + 1 : ℕ) ∧ p^2 ∣ (3^(m*p) + 2^(m*p) + 1 : ℕ)) → ¬n^2 ∣ (3^n + 2^n + 1 : ℕ)
end OMA.R_mse_1803721_R1_H2_R1
-- STEP mse-1803721.R1.H2.R1.H1
example : OMA.R_mse_1803721_R1_H2_R1.H1 := by
  unfold OMA.R_mse_1803721_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1803721.R1.H2.R1.H1
-- END mse-1803721.R1.H2.R1

-- BEGIN mse-1838931.R1

namespace OMA.R_mse_1838931_R1

/-- Wilson reflection for prime divisors of Euclid numbers q! + 1, with q an odd prime. -/
def H1 : Prop :=
    (∀ N : ℕ, ∃ p q : ℕ, N < q ∧ q < p ∧ p.Prime ∧ q.Prime ∧ p ∣ q.factorial + 1) ∧
    ∀ p q : ℕ, p.Prime → q.Prime → 2 < q → p ∣ q.factorial + 1 →
    q < p ∧ 2 < p - q ∧ q ≡ (p - q).factorial [MOD p]

def H2 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
    (∀ q : ℕ, q.Prime → 2 < q → ¬ p ∣ q.factorial + 1) →
    ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]
end OMA.R_mse_1838931_R1
-- STEP mse-1838931.R1.H1
example : OMA.R_mse_1838931_R1.H1 := by
  unfold OMA.R_mse_1838931_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1838931.R1.H1
-- END mse-1838931.R1

-- BEGIN mse-1838931.R1.H2.R1

/-! The residues of (p-3)! and (p-4)! are the unique solutions of 2q=-1 and
6q=1 modulo p. This covers safe primes and also an inverse-six family. -/
namespace OMA.R_mse_1838931_R1_H2_R1

def H1 : Prop := ∀ p q : ℕ, p.Prime → 5 < p → q.Prime → q < p →
  (p ∣ 2*q+1 ∨ 6*q ≡ 1 [MOD p]) → ∃ m : ℕ, 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]

def H2 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
  (∀ q : ℕ, q.Prime → 2 < q → ¬ p ∣ q.factorial + 1) →
  (¬ ∃ q : ℕ, q.Prime ∧ q < p ∧ (p ∣ 2*q+1 ∨ 6*q ≡ 1 [MOD p])) →
  ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]
end OMA.R_mse_1838931_R1_H2_R1
-- STEP mse-1838931.R1.H2.R1.H1
example : OMA.R_mse_1838931_R1_H2_R1.H1 := by
  unfold OMA.R_mse_1838931_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1838931.R1.H2.R1.H1
-- END mse-1838931.R1.H2.R1

-- BEGIN mse-2045783.R1

/-!
# Reduction R1 for mse-2045783

`n ∣ 1 + ∑_{k<n} k ^ (n - 1)` is the Giuga condition. Split by whether `n` is squarefree.
`H1` (non-squarefree `n` never satisfy it) is the classical easy half: if `p ^ 2 ∣ n`, the sum
modulo `p` is `n / p` copies of a full residue sum, hence `0`. `H2` is the squarefree case,
the open core of Giuga's conjecture.
-/

namespace OMA.R_mse_2045783_R1

/-- Non-squarefree `n` never satisfy the condition. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ Squarefree n → ¬ n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1)

/-- The squarefree case. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1) → n.Prime
end OMA.R_mse_2045783_R1
-- STEP mse-2045783.R1.H1
example : OMA.R_mse_2045783_R1.H1 := by
  unfold OMA.R_mse_2045783_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-2045783.R1.H1
-- END mse-2045783.R1

-- BEGIN mse-2161989.R1

/-! A Pell solution at p with denominator divisible by t descends to p*t².
The fundamental denominator descends exactly when t divides it. The squared
fundamental unit gives a second slice: if its denominator 2ab is divisible
by t and t exceeds 2a, the descended denominator is smaller than b.
In either case the squarefree kernel p itself beats the proposed record. -/

namespace OMA.R_mse_2161989_R1
open OMA.S_mse_2161989

def H1 : Prop := ∀ p t : ℕ, p.Prime → 1 < t →
    (t ∣ f p ∨ ∃ a : ℕ, p * (f p) ^ 2 + 1 = a * a ∧ 2 * a < t ∧ t ∣ 2 * a * f p) →
    f (p * t ^ 2) < f p

def H2 : Prop := ∀ s : ℕ, 46 < s → ¬ s.Prime → ¬ IsSquare s →
    (∀ p t : ℕ, p.Prime → 1 < t → s = p * t ^ 2 →
      ¬ (t ∣ f p ∨ ∃ a : ℕ, p * (f p) ^ 2 + 1 = a * a ∧ 2 * a < t ∧ t ∣ 2 * a * f p)) →
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p
end OMA.R_mse_2161989_R1
-- STEP mse-2161989.R1.H1
example : OMA.R_mse_2161989_R1.H1 := by
  unfold OMA.R_mse_2161989_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-2161989.R1.H1
-- END mse-2161989.R1

-- BEGIN mse-2615963.R1

/-!
# A congruence involving Chebyshev polynomials

The forward direction follows from the power sums of a monic polynomial over
a prime field. The reverse direction separates the square-divisor and parity
obstructions from the remaining case of an odd squarefree composite.
-/

namespace OMA.R_mse_2615963_R1

def H1 : Prop := ∀ p : ℕ, p.Prime →
  Int.ModEq (p : ℤ)
    (∑ k ∈ Finset.range p, (Polynomial.Chebyshev.C ℤ ((p : ℤ) - 1)).eval (k : ℤ)) (-1)

def H2 : Prop := ∀ n : ℕ, 1 < n →
  Int.ModEq (n : ℤ)
    (∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n : ℤ) - 1)).eval (k : ℤ)) (-1) →
  n = 2 ∨ Odd n ∧ Squarefree n

def H3 : Prop := ∀ n : ℕ, 1 < n → Odd n → Squarefree n → ¬n.Prime →
  ¬ Int.ModEq (n : ℤ)
    (∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n : ℤ) - 1)).eval (k : ℤ)) (-1)
end OMA.R_mse_2615963_R1
-- STEP mse-2615963.R1.H1
example : OMA.R_mse_2615963_R1.H1 := by
  unfold OMA.R_mse_2615963_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-2615963.R1.H1
-- STEP mse-2615963.R1.H2
example : OMA.R_mse_2615963_R1.H2 := by
  unfold OMA.R_mse_2615963_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-2615963.R1.H2
-- END mse-2615963.R1

-- BEGIN mse-2637546.R1

/-! Initial lengths and the induction for paired square-sum paths. -/

namespace OMA.R_mse_2637546_R1

private theorem path_from {n : Nat} (xs : List Nat)
    (perm : xs.Perm ((List.range n).map Nat.succ))
    (chain : xs.IsChain fun a b => IsSquare (a + b)) :
    ∃ p : Equiv.Perm (Fin n), ∀ i j : Fin n, j.val = i.val + 1 →
      IsSquare ((p i).val + 1 + ((p j).val + 1)) := by
  have len : xs.length = n := by simpa using perm.length_eq
  have dist : xs.Nodup := perm.nodup_iff.mpr (List.nodup_range.map Nat.succ_injective)
  have bounds (x : Nat) (hx : x ∈ xs) : 0 < x ∧ x ≤ n := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hx)
    have hj' := List.mem_range.mp hj
    omega
  let ix (i : Fin n) : Fin xs.length := ⟨i.val, len.symm ▸ i.isLt⟩
  have in_list (i : Fin n) : xs.get (ix i) ∈ xs := List.get_mem xs (ix i)
  let f (i : Fin n) : Fin n :=
    ⟨xs.get (ix i) - 1, by have h := bounds _ (in_list i); omega⟩
  have get (i : Fin n) : (f i).val + 1 = xs.get (ix i) := by
    have := (bounds _ (in_list i)).1
    change xs.get (ix i) - 1 + 1 = xs.get (ix i)
    omega
  have inj : Function.Injective f := by
    intro i j h
    have h' : xs.get (ix i) = xs.get (ix j) := by
      rw [← get i, ← get j, h]
    exact Fin.ext (congrArg (fun k : Fin xs.length => k.val) (dist.injective_get h'))
  let p := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨p, ?_⟩
  intro i j next
  change IsSquare ((f i).val + 1 + ((f j).val + 1))
  rw [get i, get j]
  have hj : i.val + 1 < xs.length := by rw [len, ← next]; exact j.isLt
  have adjacent := List.isChain_iff_getElem.mp chain i.val hj
  simpa only [ix, List.get_eq_getElem, next] using adjacent

def H1 : Prop :=
  ∀ n : Nat, 25 ≤ n → n < 99 →
    ∃ p : Equiv.Perm (Fin n), ∀ i j : Fin n, j.val = i.val + 1 →
      IsSquare ((p i).val + 1 + ((p j).val + 1))

def H2 : Prop :=
  let paired := fun n : Nat => ∃ s t : List Nat,
    s.Perm ((List.range n).map Nat.succ) ∧
    t.Perm ((List.range (n + 1)).map Nat.succ) ∧
    s.IsChain (fun a b => IsSquare (a + b)) ∧
    t.IsChain (fun a b => IsSquare (a + b)) ∧
    s.head? = some 1 ∧ t.head? = some 1 ∧
    s.getLast? = some (if n % 2 = 0 then 8 else 3) ∧
    t.getLast? = some (if n % 2 = 0 then 3 else 8) ∧
    ∀ x ∈ s, s.idxOf x % 2 = t.idxOf x % 2
  ∀ n : Nat, 99 ≤ n → n < 4875 → paired n

def H3 : Prop :=
  let paired := fun n : Nat => ∃ s t : List Nat,
    s.Perm ((List.range n).map Nat.succ) ∧
    t.Perm ((List.range (n + 1)).map Nat.succ) ∧
    s.IsChain (fun a b => IsSquare (a + b)) ∧
    t.IsChain (fun a b => IsSquare (a + b)) ∧
    s.head? = some 1 ∧ t.head? = some 1 ∧
    s.getLast? = some (if n % 2 = 0 then 8 else 3) ∧
    t.getLast? = some (if n % 2 = 0 then 3 else 8) ∧
    ∀ x ∈ s, s.idxOf x % 2 = t.idxOf x % 2
  ∀ n : Nat, 99 ≤ n → paired n →
    ∀ k : Nat, 24 ≤ k → k ≤ 72 → paired (49 * n + k)
end OMA.R_mse_2637546_R1
-- STEP mse-2637546.R1.H1
example : OMA.R_mse_2637546_R1.H1 := by
  unfold OMA.R_mse_2637546_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-2637546.R1.H1
-- STEP mse-2637546.R1.H2
example : OMA.R_mse_2637546_R1.H2 := by
  unfold OMA.R_mse_2637546_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-2637546.R1.H2
-- STEP mse-2637546.R1.H3
example : OMA.R_mse_2637546_R1.H3 := by
  unfold OMA.R_mse_2637546_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-2637546.R1.H3
-- END mse-2637546.R1

-- BEGIN mse-2730611.R1

-- Reduction mse-2730611.R1 of A congruence involving Fibonacci polynomials
-- Credit: @noaholland
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of MSE 2730611: the prime direction and the open converse

Classical slice, not progress on the converse.

* `H1` (the direction proved in the answer on Math.SE): if `p` is prime then
  `∑_{k < p} F_p(k) ≡ -1 (mod p)`. `F_p` is monic of degree `p - 1`, and modulo `p` the power sums
  `∑_{x} x ^ j` over the residues vanish for `j < p - 1` and equal `-1` for `j = p - 1`, so only
  the leading coefficient survives.
* `H2` (the open converse): for `n ≥ 2` the congruence forces `n` to be prime. The source reports
  the equivalence for all `2 ≤ n < 1500`; no proof of this direction is known.
-/

namespace OMA.R_mse_2730611_R1

open OMA.S_mse_2730611 Polynomial

/-- The prime direction: the congruence holds at every prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    Int.ModEq (p : ℤ) (∑ k ∈ Finset.range p, (fibPoly p).eval (k : ℤ)) (-1)

/-- The open converse: the congruence at `n ≥ 2` forces `n` to be prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    Int.ModEq (n : ℤ) (∑ k ∈ Finset.range n, (fibPoly n).eval (k : ℤ)) (-1) → n.Prime
end OMA.R_mse_2730611_R1
-- STEP mse-2730611.R1.H1
example : OMA.R_mse_2730611_R1.H1 := by
  unfold OMA.R_mse_2730611_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-2730611.R1.H1
-- END mse-2730611.R1

-- BEGIN mse-2751881.R1

namespace OMA.R_mse_2751881_R1

def H1 : Prop :=
  ∀ n : ℤ, (∃ (h : ℤ) (m : ℕ), n = 4*h^3 + 54*h*m ∧
      ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m)) → ∃ a b c d : ℤ, n = a^3 + b^3 + c^3 + d^3

def H2 : Prop :=
  ∀ n : ℤ, (n % 9 = 4 ∨ n % 9 = 5) → ¬ (∃ (h : ℤ) (m : ℕ), n = 4*h^3 + 54*h*m ∧
      ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m)) → ∃ a b c d : ℤ, n = a^3 + b^3 + c^3 + d^3
end OMA.R_mse_2751881_R1
-- STEP mse-2751881.R1.H1
example : OMA.R_mse_2751881_R1.H1 := by
  unfold OMA.R_mse_2751881_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-2751881.R1.H1
-- END mse-2751881.R1

-- BEGIN mse-3202090.R1

/- Both base primes occur to valuation one in the common value.
Lifting the exponent at the multiplicative order gives two Fermat
quotient obstructions and excludes either prime from the other
exponent minus one. H2 retains uniqueness under these restrictions. -/
namespace OMA.R_mse_3202090_R1

def H1 : Prop :=
  ∀ p q n m : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p → 1 < n → 1 < m →
    p ^ n - p = q ^ m - q →
    (¬ p ^ 2 ∣ q ^ (p - 1) - 1) ∧ (¬ q ^ 2 ∣ p ^ (q - 1) - 1) ∧
    (¬ p ∣ m - 1) ∧ (¬ q ∣ n - 1)

def H2 : Prop :=
  ∀ p q n m : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p → 1 < n → 1 < m →
    (¬ p ^ 2 ∣ q ^ (p - 1) - 1) → (¬ q ^ 2 ∣ p ^ (q - 1) - 1) →
    (¬ p ∣ m - 1) → (¬ q ∣ n - 1) →
    p ^ n - p = q ^ m - q → p = 13 ∧ n = 3 ∧ q = 3 ∧ m = 7
end OMA.R_mse_3202090_R1
-- STEP mse-3202090.R1.H1
example : OMA.R_mse_3202090_R1.H1 := by
  unfold OMA.R_mse_3202090_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-3202090.R1.H1
-- END mse-3202090.R1

-- BEGIN mse-3257373.R1

/-!
# Reduction of MSE 3257373: where can the floor of zeta at a negative integer be prime?

Classical slice, not progress on the conjecture. By the functional equation the values of zeta
at negative integers are `ζ(-n) = (-1)^n B_{n+1}/(n+1)`. Three classical facts settle every `n`
outside the class `n ≡ 3 (mod 4)` and the claimed exceptional value:

* `H1`, part 1: the trivial zeros, `ζ(-2k) = 0`, so the floor is `0` for even `n ≥ 2`;
* `H1`, part 2: the sign of the Bernoulli numbers, `(-1)^(k+1) B_{2k} > 0` (from Euler's
  formula for `ζ(2k) > 0`), so `ζ(-(4j+1)) = -B_{4j+2}/(4j+2) < 0` and the floor is negative;
* `H1`, part 3: `B_24 = -236364091/2730`, so `⌊ζ(-23)⌋ = ⌊236364091/65520⌋ = 3607` (prime).

`H2` is the open core: for `n ≡ 3 (mod 4)`, `n ≠ 23`, the positive value `⌊B_{n+1}/(n+1)⌋` is
never prime.
-/

namespace OMA.R_mse_3257373_R1

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → OMA.S_mse_3257373.floorZetaNeg (2 * k) = 0) ∧
  (∀ j : ℕ, OMA.S_mse_3257373.floorZetaNeg (4 * j + 1) < 0) ∧
  OMA.S_mse_3257373.floorZetaNeg 23 = 3607

def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 3 → n ≠ 23 → ∀ p : ℕ, p.Prime →
    OMA.S_mse_3257373.floorZetaNeg n ≠ (p : ℤ)
end OMA.R_mse_3257373_R1
-- STEP mse-3257373.R1.H1
example : OMA.R_mse_3257373_R1.H1 := by
  unfold OMA.R_mse_3257373_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-3257373.R1.H1
-- END mse-3257373.R1

-- BEGIN mse-3358067.R1

-- Reduction mse-3358067.R1 of: there is no n ≠ 3 with arctan 1 + ⋯ + arctan n = kπ/2.
-- Credit: @futurum-dev

/-!
# From a sum of arctangents to a square product

Write `θₙ = arctan 1 + ⋯ + arctan n` and `Qₙ = (1² + 1)(2² + 1)⋯(n² + 1)`. Since
`cos (arctan m) = 1 / √(1 + m²)` and `sin (arctan m) = m / √(1 + m²)`, the angle addition formulas
give, by induction, integers `A, B` with `√Qₙ cos θₙ = A`, `√Qₙ sin θₙ = B` and `Qₙ = A² + B²`
(`A + Bi = (1 + i)(1 + 2i)⋯(1 + ni)`). If `θₙ = kπ/2` then `2AB = Qₙ sin (kπ) = 0`, so `Qₙ` is the
square of an integer. Hence the problem follows from: `Qₙ` is a square only for `n = 3`
(for `n = 1, 2` the products `2` and `10` are checked directly).

* `H1`: `Qₙ` is not a square for `4 ≤ n ≤ 200` (a finite check: some `j ≤ n` has a prime
  factor `p > 2n` of `j² + 1`, which then divides `Qₙ` exactly once).
* `H2`: `Qₙ` is not a square for `n > 200`. This is the tail of Cilleruelo's theorem
  (J. Cilleruelo, *Squares in (1² + 1)⋯(n² + 1)*, J. Number Theory 128 (2008) 2488–2491).
-/

namespace OMA.R_mse_3358067_R1

open Real Finset

/-- The product `(1² + 1)(2² + 1)⋯(n² + 1)` is not a square for `4 ≤ n ≤ 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 200 → ¬ IsSquare (∏ j ∈ Finset.Icc 1 n, (j ^ 2 + 1))

/-- The product `(1² + 1)(2² + 1)⋯(n² + 1)` is not a square for `n > 200` (Cilleruelo). -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → ¬ IsSquare (∏ j ∈ Finset.Icc 1 n, (j ^ 2 + 1))

lemma key (n : ℕ) : ∃ A B : ℤ,
    √((∏ j ∈ Finset.Icc 1 n, (j ^ 2 + 1) : ℕ) : ℝ) *
        cos (∑ j ∈ Finset.Icc 1 n, arctan (j : ℝ)) = A ∧
    √((∏ j ∈ Finset.Icc 1 n, (j ^ 2 + 1) : ℕ) : ℝ) *
        sin (∑ j ∈ Finset.Icc 1 n, arctan (j : ℝ)) = B ∧
    ((∏ j ∈ Finset.Icc 1 n, (j ^ 2 + 1) : ℕ) : ℤ) = A ^ 2 + B ^ 2 := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨A, B, hA, hB, hQ⟩ := ih
    refine ⟨A - (n + 1) * B, B + (n + 1) * A, ?_, ?_, ?_⟩
    · rw [Finset.prod_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      push_cast at hA hB ⊢
      have hm : (0 : ℝ) < 1 + ((n : ℝ) + 1) ^ 2 := by positivity
      have hs : √(1 + ((n : ℝ) + 1) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hm).ne'
      rw [Real.sqrt_mul (by positivity), cos_add, cos_arctan, sin_arctan, add_comm (((n:ℝ)+1)^2) 1]
      field_simp
      linear_combination hA - ((n:ℝ) + 1) * hB
    · rw [Finset.prod_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      push_cast at hA hB ⊢
      have hm : (0 : ℝ) < 1 + ((n : ℝ) + 1) ^ 2 := by positivity
      have hs : √(1 + ((n : ℝ) + 1) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hm).ne'
      rw [Real.sqrt_mul (by positivity), sin_add, cos_arctan, sin_arctan, add_comm (((n:ℝ)+1)^2) 1]
      field_simp
      linear_combination hB + ((n:ℝ) + 1) * hA
    · rw [Finset.prod_Icc_succ_top (by omega)]
      push_cast at hQ ⊢
      rw [hQ]
      ring

lemma square_of_eq (n : ℕ) (k : ℤ) (hk : ∑ j ∈ Finset.Icc 1 n, arctan (j : ℝ) = k * π / 2) :
    IsSquare (∏ j ∈ Finset.Icc 1 n, (j ^ 2 + 1)) := by
  obtain ⟨A, B, hA, hB, hQ⟩ := key n
  set Q : ℕ := ∏ j ∈ Finset.Icc 1 n, (j ^ 2 + 1) with hQdef
  set θ := ∑ j ∈ Finset.Icc 1 n, arctan (j : ℝ)
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hAB : ((A * B : ℤ) : ℝ) = 0 := by
    have h2 : sin (2 * θ) = 0 := by
      rw [hk, show 2 * ((k : ℝ) * π / 2) = (k : ℝ) * π by ring]
      exact Real.sin_int_mul_pi k
    rw [Real.sin_two_mul] at h2
    have hsq : √(Q : ℝ) * √(Q : ℝ) = Q := Real.mul_self_sqrt hQ0
    push_cast
    rw [← hA, ← hB]
    calc √(Q : ℝ) * cos θ * (√(Q : ℝ) * sin θ) = (√(Q : ℝ) * √(Q : ℝ)) * (sin θ * cos θ) := by
          ring
      _ = 0 := by
          have : sin θ * cos θ = 0 := by linarith [h2]
          rw [this, mul_zero]
  have hAB' : A * B = 0 := by exact_mod_cast hAB
  rcases mul_eq_zero.1 hAB' with h | h
  · refine ⟨B.natAbs, ?_⟩
    have : (Q : ℤ) = ((B.natAbs * B.natAbs : ℕ) : ℤ) := by
      rw [hQ, h, Int.natAbs_mul_self]
      ring
    exact_mod_cast this
  · refine ⟨A.natAbs, ?_⟩
    have : (Q : ℤ) = ((A.natAbs * A.natAbs : ℕ) : ℤ) := by
      rw [hQ, h, Int.natAbs_mul_self]
      ring
    exact_mod_cast this

lemma not_square_small (r : ℕ) (hr : r = 2 ∨ r = 10) : ¬ IsSquare r := by
  rintro ⟨m, hm⟩
  have : m ≤ 4 := by rcases hr with rfl | rfl <;> nlinarith
  interval_cases m <;> omega
end OMA.R_mse_3358067_R1
-- STEP mse-3358067.R1.H1
example : OMA.R_mse_3358067_R1.H1 := by
  unfold OMA.R_mse_3358067_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-3358067.R1.H1
-- STEP mse-3358067.R1.H2
example : OMA.R_mse_3358067_R1.H2 := by
  unfold OMA.R_mse_3358067_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-3358067.R1.H2
-- END mse-3358067.R1

-- BEGIN mse-3534503.R1

/-! Suppose p occurs in the odd base to an exponent congruent to 1 modulo 3.
Then the divisor sum contains the factor p²+p+1. Divisibility into a power
forces a prime q from this factor into the complementary cofactor, with q=3
or q congruent to 1 modulo 3. The residual conjecture concerns bases that
satisfy this closure condition for every such p. -/

namespace OMA.R_mse_3534503_R1
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∀ p t j m : ℕ, p.Prime → p.Coprime t →
    σ 1 ((p ^ (3 * j + 1) * t) ^ 2) ∣ ((p ^ (3 * j + 1) * t) ^ 2) ^ m →
    ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ q ∣ p ^ 2 + p + 1 ∧ (q = 3 ∨ q % 3 = 1)

def H2 : Prop := ∀ k : ℕ, 1 ≤ k →
    (∀ p t j : ℕ, p.Prime → p.Coprime t → 2 * k + 1 = p ^ (3 * j + 1) * t →
      ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ q ∣ p ^ 2 + p + 1 ∧ (q = 3 ∨ q % 3 = 1)) →
    ∀ m : ℕ, ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m
end OMA.R_mse_3534503_R1
-- STEP mse-3534503.R1.H1
example : OMA.R_mse_3534503_R1.H1 := by
  unfold OMA.R_mse_3534503_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-3534503.R1.H1
-- END mse-3534503.R1

-- BEGIN mse-3587363.R1

-- Reduction mse-3587363.R1 of If n! + k is a perfect power with k > 3, must n ≤ k?
-- Credit: @marcusbuffett

/-!
# A simple prime factor of `k` below `n / 2` excludes `n! + k = a^b`

Classical valuation argument (as for Brocard-type equations): if a prime `p` divides `k` exactly
once and `2p ≤ n`, then `p² ∣ n!` (both `p` and `2p` occur in the product), so `n! + k` is
divisible by `p` but not by `p²`; a perfect power `a^b`, `b ≥ 2`, divisible by `p` is divisible
by `p²`. So `n! + k` is not a perfect power.

* `H1` (proved in the step): that argument, for all `n, k, a, b, p`.
* `H2` (open core): a counterexample with `n > k` would need every prime `p` dividing `k`
  exactly once to satisfy `n < 2p`. Since `p ≤ k < n`, such a `p` exceeds `k / 2`, so `k = p`.
  Hence `H2` only concerns powerful `k` (every prime exponent at least 2) and prime `k` with
  `k < n < 2k`.

This is the elementary part of the problem, not progress on the powerful or prime cases.
-/

namespace OMA.R_mse_3587363_R1

/-- A prime dividing `k` exactly once with `2p ≤ n` makes `n! + k` a non-power. -/
def H1 : Prop :=
  ∀ n k a b p : ℕ, 2 ≤ b → n.factorial + k = a ^ b → p.Prime → p ∣ k → ¬ p ^ 2 ∣ k →
    2 * p ≤ n → False

/-- The open core: no counterexample `n > k > 3` all of whose simple prime factors `p` of `k`
satisfy `n < 2p` (that is, `k` powerful, or `k` prime with `k < n < 2k`). -/
def H2 : Prop :=
  ∀ n k a b : ℕ, 3 < k → 2 ≤ b → n.factorial + k = a ^ b → k < n →
    (∀ p : ℕ, p.Prime → p ∣ k → ¬ p ^ 2 ∣ k → n < 2 * p) → False
end OMA.R_mse_3587363_R1
-- STEP mse-3587363.R1.H1
example : OMA.R_mse_3587363_R1.H1 := by
  unfold OMA.R_mse_3587363_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-3587363.R1.H1
-- END mse-3587363.R1

-- BEGIN mse-3587363.R1.H2.R1.H1.R1

/-! A prime offset cannot give a square: a square modulo n! would make every
prime below p a quadratic residue modulo p, by quadratic reciprocity. -/
namespace OMA.R_mse_3587363_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n p x : ℕ, p.Prime → 3 < p → p ≤ n → n.factorial+p ≠ x^2

def H2 : Prop := ∀ p j a b : ℕ, p.Prime → 3 < p → 0 < j → j < p →
  (j.factorial : ZMod p) = 1 → 2 ≤ b → Odd b → (p+j).factorial+p ≠ a^b
end OMA.R_mse_3587363_R1_H2_R1_H1_R1
-- STEP mse-3587363.R1.H2.R1.H1.R1.H1
example : OMA.R_mse_3587363_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_mse_3587363_R1_H2_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-3587363.R1.H2.R1.H1.R1.H1
-- END mse-3587363.R1.H2.R1.H1.R1

-- BEGIN mse-468037.R1

-- Reduction mse-468037.R1 of Math.SE 468037 (can an odd perfect number be divisible by 101?)
-- Credit: @marcusbuffett

/-!
# Odd perfect numbers divisible by 101: Euler's form, and the open rest

The question asks whether an odd perfect number can be divisible by `101`; `main` states that it
cannot. This separates the classical theorem of Euler from the open part. It is a classical
structural result, not progress on the question itself.

* `H1` (Euler): every odd perfect number is `q^k m^2` with `q` prime, `q ≡ k ≡ 1 (mod 4)` and
  `gcd(q, m) = 1`. Proof: `σ(N) = 2N` with `N` odd, so `σ(N) ≡ 2 (mod 4)`; for an odd prime `p`,
  `σ(p^a) = 1 + p + ⋯ + p^a` is odd exactly when `a` is even, and is `≡ 2 (mod 4)` exactly when
  `p ≡ a ≡ 1 (mod 4)`; multiplicativity of `σ` over coprime factors then gives the form.
* `H2`: no odd perfect number in Euler's form is divisible by `101`. This is the open question.
-/

namespace OMA.R_mse_468037_R1

/-- Euler's theorem on the form of odd perfect numbers. -/
def H1 : Prop :=
  ∀ N : ℕ, Odd N → Nat.Perfect N →
    ∃ q k m : ℕ, q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ q.Coprime m ∧ N = q ^ k * m ^ 2

/-- The open part: an odd perfect number in Euler's form is not divisible by `101`. -/
def H2 : Prop :=
  ∀ N q k m : ℕ, Odd N → Nat.Perfect N → q.Prime → q % 4 = 1 → k % 4 = 1 → q.Coprime m →
    N = q ^ k * m ^ 2 → ¬ 101 ∣ N
end OMA.R_mse_468037_R1
-- STEP mse-468037.R1.H1
example : OMA.R_mse_468037_R1.H1 := by
  unfold OMA.R_mse_468037_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-468037.R1.H1
-- END mse-468037.R1

-- BEGIN mse-4815847.R2.H1.R1

/-!
A simultaneous sign reversal normalizes both coefficients to positive. A separate
argument for the steeper directions only needs binomial sums in the final two rows.
The second subgoal confines the remaining positive directions to `2a < (N - 5)b`.

Source: https://mathoverflow.net/questions/514243
Credit: @studer
-/

namespace OMA.R_mse_4815847_R2_H1_R1

open OMA.S_mse_4815847 Finset

/-- The direction range in which every putative balanced cut reduces to two rows. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ a b c : ℝ, 0 < a → 0 < b → ((N : ℝ) - 5) * b ≤ 2 * a →
    (∀ p ∈ entries N, side a b c p ≠ 0) →
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2

/-- The remaining positive directions. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ a b c : ℝ, 0 < a → 0 < b → 2 * a < ((N : ℝ) - 5) * b →
    (∀ p ∈ entries N, side a b c p ≠ 0) →
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2
end OMA.R_mse_4815847_R2_H1_R1
-- STEP mse-4815847.R2.H1.R1.H1
example : OMA.R_mse_4815847_R2_H1_R1.H1 := by
  unfold OMA.R_mse_4815847_R2_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-4815847.R2.H1.R1.H1
-- END mse-4815847.R2.H1.R1

-- BEGIN mse-4887134.R1

-- Reduction mse-4887134.R1 of A Fermat test for numbers of the form 3 * 2 ^ k + 1
-- Credit: @noaholland
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of MSE 4887134: Fermat's little theorem and the open converse

Classical slice, not progress on the converse.

* `H1` (Fermat's little theorem): if `N = 3 * 2 ^ k + 1` is prime then `2 ^ (N - 1) ≡ 1 (mod N)`.
* `H2` (the open converse): no composite `N = 3 * 2 ^ k + 1` with `k ≥ 1` is a base-2 Fermat
  pseudoprime. A direct search finds none for `k ≤ 4000`; the source reports none for
  `k ≤ 20909`.
-/

namespace OMA.R_mse_4887134_R1

/-- Fermat's little theorem for the primes of the form `3 * 2 ^ k + 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (3 * 2 ^ k + 1).Prime → Nat.ModEq (3 * 2 ^ k + 1) (2 ^ (3 * 2 ^ k)) 1

/-- The open converse: the base-2 Fermat congruence forces `3 * 2 ^ k + 1` to be prime. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Nat.ModEq (3 * 2 ^ k + 1) (2 ^ (3 * 2 ^ k)) 1 → (3 * 2 ^ k + 1).Prime
end OMA.R_mse_4887134_R1
-- STEP mse-4887134.R1.H1
example : OMA.R_mse_4887134_R1.H1 := by
  unfold OMA.R_mse_4887134_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-4887134.R1.H1
-- END mse-4887134.R1

-- BEGIN mse-4887134.R1.H2.R2

/-! A simultaneous periodic sieve on the exponent. If a listed congruence holds,
a prime divisor of N sees the iterated-squaring orbit of 8 miss 1 forever. -/
namespace OMA.R_mse_4887134_R1_H2_R2

def H1 : Prop := ∀ k : ℕ, 2 ^ (3*2^k) ≡ 1 [MOD 3*2^k+1] → k % 10 ≠ 7 ∧ k % 18 ≠ 14 ∧ k % 28 ≠ 9 ∧ k % 36 ≠ 28 ∧ k % 52 ≠ 9 ∧ k % 58 ≠ 37 ∧ k % 60 ≠ 24 ∧ k % 66 ≠ 60 ∧ k % 39 ≠ 29 ∧ k % 82 ≠ 51 ∧ k % 100 ≠ 81 ∧ k % 51 ≠ 42 ∧ k % 106 ≠ 89

def H2 : Prop := ∀ k : ℕ, 1 ≤ k → (k % 10 ≠ 7 ∧ k % 18 ≠ 14 ∧ k % 28 ≠ 9 ∧ k % 36 ≠ 28 ∧ k % 52 ≠ 9 ∧ k % 58 ≠ 37 ∧ k % 60 ≠ 24 ∧ k % 66 ≠ 60 ∧ k % 39 ≠ 29 ∧ k % 82 ≠ 51 ∧ k % 100 ≠ 81 ∧ k % 51 ≠ 42 ∧ k % 106 ≠ 89) → 2 ^ (3*2^k) ≡ 1 [MOD 3*2^k+1] → (3*2^k+1).Prime
end OMA.R_mse_4887134_R1_H2_R2
-- STEP mse-4887134.R1.H2.R2.H1
example : OMA.R_mse_4887134_R1_H2_R2.H1 := by
  unfold OMA.R_mse_4887134_R1_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-4887134.R1.H2.R2.H1
-- END mse-4887134.R1.H2.R2

-- BEGIN mse-4941096.R1

namespace CleanArcs
open OMA.S_mse_4941096 Finset

/-- There is no infinite directed walk consisting entirely of arcs whose endpoints
have disjoint out-neighbourhoods. The walk may repeat vertices. -/
theorem no_walk {out : ℤ → Finset ℤ} (h : exampleGraph out) (f : ℕ → ℤ)
    (edge : ∀ j, f (j+1) ∈ out (f j))
    (clean : ∀ j, Disjoint (out (f j)) (out (f (j+1)))) : False := by
  classical
  obtain ⟨_,_,conn,⟨W,bound⟩,tight⟩ := h
  have sub (j : ℕ) : out (f (j+1)) ⊆ second out (f j) := by
    intro y hy
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,edge j,hy⟩,fun e => disjoint_left.mp (clean j) e hy⟩
  let deg (i : ℕ) := (out (f i)).card
  have drop (j : ℕ) : deg (j+1) ≤ deg j := by
    change (out (f (j+1))).card ≤ (out (f j)).card
    rw [tight (f j)]
    exact card_le_card (sub _)
  have ex : ∃ d : ℕ, ∃ i, deg i = d := ⟨_,0,rfl⟩
  obtain ⟨i,hi⟩ := Nat.find_spec ex
  have eqdeg : ∀ j ≥ i, deg j = Nat.find ex := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact hi
    | succ j _ ih => exact Nat.le_antisymm ((drop j).trans ih.le) (Nat.find_min' ex ⟨_,rfl⟩)
  have layer {j : ℕ} (hj : i ≤ j) {x y : ℤ} (hx : x ∈ out (f j)) (hy : y ∈ out x) :
      y ∈ out (f j) ∨ y ∈ out (f (j+1)) := by
    have eq : out (f (j+1)) = second out (f j) := by
      apply eq_of_subset_of_card_le (sub j)
      rw [←tight]
      exact (eqdeg j hj).trans (eqdeg (j+1) (by omega)).symm |>.le
    by_cases already : y ∈ out (f j)
    · exact .inl already
    · exact .inr (eq ▸ mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx,hy⟩,already⟩)
  have norep {a b : ℕ} (ha : i ≤ a) (hab : a < b) : f a ≠ f b := by
    intro hh
    let S := (Ico a b).biUnion (fun j => out (f j))
    obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset S
    have start : f (a+1) ∈ S := mem_biUnion.mpr ⟨a,mem_Ico.mpr ⟨le_rfl,hab⟩,edge a⟩
    have closed {x y : ℤ} (hx : x ∈ S) (hy : y ∈ out x) : y ∈ S := by
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
      obtain ⟨lo,up⟩ := mem_Ico.mp hj
      rcases layer (ha.trans lo) hxj hy with stay | advance
      · exact mem_biUnion.mpr ⟨j,hj,stay⟩
      by_cases e : j+1 = b
      · rw [e,←hh] at advance
        exact mem_biUnion.mpr ⟨a,mem_Ico.mpr ⟨le_rfl,hab⟩,advance⟩
      · exact mem_biUnion.mpr ⟨j+1,mem_Ico.mpr ⟨by omega,by omega⟩,advance⟩
    have trap {w : ℤ} (walk : Relation.ReflTransGen (fun u v => v ∈ out u) (f (a+1)) w) : w ∈ S := by
      induction walk with
      | refl => exact start
      | tail _ e ih => exact closed ih e
    exact hz (trap (conn _ _))
  let g (j : ℕ) := f (i+j)
  have inj : Function.Injective g := by
    intro a b eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact norep (a:=i+a) (b:=i+b) (by omega) (by omega) eq
    · exact norep (a:=i+b) (b:=i+a) (by omega) (by omega) eq.symm
  have finite := (Set.finite_Icc (-(W:ℤ)) (W:ℤ)).preimage inj.injOn
  obtain ⟨k,hk⟩ := finite.bddAbove
  have escape {j : ℕ} (hj : k < j) : (0:ℤ) ∉ out (g j) := by
    intro hh
    have ⟨lo,hi'⟩ := bound _ _ hh
    have mem : j ∈ g ⁻¹' Set.Icc (-(W:ℤ)) (W:ℤ) := ⟨by omega,by omega⟩
    exact (Nat.not_lt_of_ge (hk mem)) hj
  have trap {z : ℤ} (walk : Relation.ReflTransGen (fun u v => v ∈ out u) (g (k+2)) z) :
      ∃ j > k, z ∈ out (g j) := by
    induction walk with
    | refl => exact ⟨k+1,by omega,edge (i+(k+1))⟩
    | tail _ next ih =>
      obtain ⟨j,hj,prev⟩ := ih
      rcases layer (j:=i+j) (by omega) prev next with stay | advance
      · exact ⟨j,hj,stay⟩
      · exact ⟨j+1,by omega,advance⟩
  obtain ⟨j,hj,hz⟩ := trap (conn _ 0)
  exact escape hj hz

theorem all_successors_share {out : ℤ → Finset ℤ} (h : exampleGraph out) :
    ∃ v : ℤ, ∀ w ∈ out v, ∃ z ∈ out v, z ∈ out w := by
  classical
  by_contra! all
  choose next he hd using all
  let f (n : ℕ) := Nat.rec (motive:=fun _ => ℤ) 0 (fun _ x => next x) n
  apply no_walk h f (fun j => he (f j))
  intro j
  exact disjoint_left.mpr (fun {z} hz hz' => hd (f j) z hz hz')

theorem min_degree_terminal {out : ℤ → Finset ℤ} (h : exampleGraph out) :
    ∃ v : ℤ, (∀ x, (out v).card ≤ (out x).card) ∧
      ∀ w ∈ out v, ∃ z ∈ out v, z ∈ out w := by
  classical
  have exists_degree : ∃ d : ℕ, ∃ x : ℤ, (out x).card = d := ⟨_,0,rfl⟩
  obtain ⟨v,hv⟩ := Nat.find_spec exists_degree
  let D := {x : ℤ // (out x).card = Nat.find exists_degree}
  have minimum (x : ℤ) : Nat.find exists_degree ≤ (out x).card := Nat.find_min' exists_degree ⟨x,rfl⟩
  by_contra! neg
  have pick (x : D) : ∃ y : D, y.val ∈ out x.val ∧ Disjoint (out x.val) (out y.val) := by
    obtain ⟨w,hw,hd⟩ := neg x.val (fun z => x.property.le.trans (minimum z))
    have dj : Disjoint (out x.val) (out w) := disjoint_left.mpr (fun {z} hz hwz => hd z hz hwz)
    have sub : out w ⊆ second out x.val := fun z hz => mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨_,hw,hz⟩, fun he => disjoint_left.mp dj he hz⟩
    have le := card_le_card sub
    rw [←h.2.2.2.2,x.property] at le
    exact ⟨⟨w,Nat.le_antisymm le (minimum w)⟩,hw,dj⟩
  choose step he hd using pick
  let f (n : ℕ) := Nat.rec (motive:=fun _ => D) ⟨v,hv⟩ (fun _ y => step y) n
  exact no_walk h (fun n => (f n).val) (fun n => he (f n)) (fun n => hd (f n))

end CleanArcs

namespace OMA.R_mse_4941096_R1
open OMA.S_mse_4941096

/-- Positive simple paths of unbounded length have a positive directed ray. -/
def H1 : Prop := ∀ out : ℤ → Finset ℤ, exampleGraph out →
  ∃ f : ℕ → ℤ, Function.Injective f ∧ (∀ i, f (i+1) ∈ out (f i)) ∧ ∀ i, 0 < f i

/-- An upper barrier for shared out-neighbours along a positive simple ray,
within the remaining minimum-degree case. -/
def H2 : Prop := ∀ out : ℤ → Finset ℤ, exampleGraph out →
  (∃ v : ℤ, (∀ x, (out v).card ≤ (out x).card) ∧ ∀ w ∈ out v, ∃ z ∈ out v, z ∈ out w) →
  ∀ f : ℕ → ℤ, Function.Injective f → (∀ i, f (i+1) ∈ out (f i)) → (∀ i, 0 < f i) →
  ∃ B : ℤ, ∀ i, B < f i → Disjoint (out (f i)) (out (f (i+1)))
end OMA.R_mse_4941096_R1
-- STEP mse-4941096.R1.H1
example : OMA.R_mse_4941096_R1.H1 := by
  unfold OMA.R_mse_4941096_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-4941096.R1.H1
-- END mse-4941096.R1

-- BEGIN mse-4987006.R1

/-!
# Reduction of MSE 4987006: are cages Hamiltonian?

Classical slice, not progress on the question. A simple graph has girth at least `3`, so a cage
of girth `g ≤ 2` does not exist, and the `(r, 3)`-cages are exactly the complete graphs
`K_(r+1)`: an `r`-regular graph has at least `r + 1` vertices, `K_(r+1)` is `r`-regular of
girth `3`, and an `r`-regular graph on `r + 1` vertices is complete. A complete graph on at
least `3` vertices is Hamiltonian. This is `H1`.

`H2` is the open core: every `(r, g)`-cage with `r ≥ 3`, `g ≥ 4`, other than the Petersen graph,
is Hamiltonian.
-/

namespace OMA.R_mse_4987006_R1

open SimpleGraph

def H1 : Prop :=
  ∀ r g n : ℕ, 3 ≤ r → g ≤ 3 → ∀ G : SimpleGraph (Fin n),
    OMA.S_mse_4987006.IsCage r g n G → G.IsHamiltonian

def H2 : Prop :=
  ∀ r g n : ℕ, 3 ≤ r → 4 ≤ g → ∀ G : SimpleGraph (Fin n),
    OMA.S_mse_4987006.IsCage r g n G → IsEmpty (G ≃g OMA.S_mse_4987006.petersenGraph) →
      G.IsHamiltonian
end OMA.R_mse_4987006_R1
-- STEP mse-4987006.R1.H1
example : OMA.R_mse_4987006_R1.H1 := by
  unfold OMA.R_mse_4987006_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-4987006.R1.H1
-- END mse-4987006.R1

-- BEGIN mse-5049175.R1

/-!
# Reduction of MSE 5049175: the gcd of two Faulhaber polynomials

Classical slice, not progress on the conjecture. Write `f_n` for the Faulhaber polynomial. The
conjectured gcd is always a common divisor, by the classical divisibilities of Faulhaber and
Jacobi:

* `f_1 = x(x+1)/2` divides every `f_n` with `n ≥ 1` (roots `0` and `-1`);
* `f_2 = x(x+1)(2x+1)/6` divides `f_n` for even `n ≥ 2` (also the root `-1/2`, from the
  symmetry `B_k(1-x) = (-1)^k B_k(x)` of the Bernoulli polynomials);
* `f_3 = x^2(x+1)^2/4` divides `f_n` for odd `n ≥ 3` (double roots at `0` and `-1`, since
  `f_n' = B_n(x+1)` and the odd Bernoulli numbers vanish).

`H1` is this lower bound; `H2` is the open core: the gcd has no further common factor.
-/

namespace OMA.R_mse_5049175_R1

open Polynomial

def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → OMA.S_mse_5049175.f 1 ∣ OMA.S_mse_5049175.f n) ∧
  (∀ n : ℕ, 2 ≤ n → Even n → OMA.S_mse_5049175.f 2 ∣ OMA.S_mse_5049175.f n) ∧
  (∀ n : ℕ, 3 ≤ n → Odd n → OMA.S_mse_5049175.f 3 ∣ OMA.S_mse_5049175.f n)

def H2 : Prop :=
  ∀ n m : ℕ, 1 < n → 1 < m → n ≠ m → ¬ (n = 9 ∧ m = 10) → ¬ (n = 10 ∧ m = 9) →
    gcd (OMA.S_mse_5049175.f n) (OMA.S_mse_5049175.f m) ∣
      (if Odd n ∧ Odd m then OMA.S_mse_5049175.f 3
        else if Even n ∧ Even m then OMA.S_mse_5049175.f 2 else OMA.S_mse_5049175.f 1)
end OMA.R_mse_5049175_R1
-- STEP mse-5049175.R1.H1
example : OMA.R_mse_5049175_R1.H1 := by
  unfold OMA.R_mse_5049175_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-5049175.R1.H1
-- END mse-5049175.R1

-- BEGIN mse-5097283.R1

-- Reduction mse-5097283.R1 of Are $1,2,5,10$ the only solutions of $3^{n+1} \pmod {2^n} > 2^n-1.5^n$?
-- Credit: @futurum-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# From a real inequality to a finite check plus an integer tail

Multiplying by `2^n > 0`, the inequality `(3^(n+1) mod 2^n) > 2^n - (3/2)^n` is equivalent to the
natural-number inequality `4^n < (3^(n+1) mod 2^n) * 2^n + 3^n` (lemma `key`).

* `H1`: for `1 ≤ n ≤ 5000` the natural-number inequality holds exactly for `n = 1, 2, 5, 10`
  (a finite computation).
* `H2`: for `n > 5000` it never holds, i.e. `(3^(n+1) mod 2^n) * 2^n + 3^n ≤ 4^n`. Equivalently
  `2^n - (3^(n+1) mod 2^n) ≥ (3/2)^n`: the distance from `3 (3/2)^n` up to the next integer is at
  least `(3/4)^n`. Mahler-type bounds give this only for all sufficiently large `n`, ineffectively.
-/

namespace OMA.R_mse_5097283_R1

/-- The finite range `1 ≤ n ≤ 5000`, in natural-number form. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 5000 →
    (4 ^ n < 3 ^ (n + 1) % 2 ^ n * 2 ^ n + 3 ^ n ↔ n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 10)

/-- The open tail `n > 5000`, in natural-number form. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → 3 ^ (n + 1) % 2 ^ n * 2 ^ n + 3 ^ n ≤ 4 ^ n

lemma key (n r : ℕ) : ((r : ℝ) > 2 ^ n - (3 / 2 : ℝ) ^ n) ↔ 4 ^ n < r * 2 ^ n + 3 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have e : (3 / 2 : ℝ) ^ n = 3 ^ n / 2 ^ n := by rw [div_pow]
  have e4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [gt_iff_lt, e, sub_lt_iff_lt_add, ← @Nat.cast_lt ℝ]
  push_cast
  rw [e4]
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h h2
    rw [add_mul, div_mul_cancel₀ _ h2.ne'] at this
    linarith
  · intro h
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.mp hc) h2.le
    rw [add_mul, div_mul_cancel₀ _ h2.ne'] at this
    linarith
end OMA.R_mse_5097283_R1
-- STEP mse-5097283.R1.H1
example : OMA.R_mse_5097283_R1.H1 := by
  unfold OMA.R_mse_5097283_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-5097283.R1.H1
-- END mse-5097283.R1

-- BEGIN mse-5153990.R1

/-!
# Reduction of MSE 5153990 (Mohanty–Mohanty Conjecture 4): Fibonacci Pythagorean numbers

Classical slice, not progress on the conjecture. The area of a right triangle with integer sides
is a multiple of `6` (in a Pythagorean triple one leg is divisible by `3`, and the product of
the legs by `4`). Since `gcd(F_n, F_m) = F_(gcd(n, m))`, `2 ∣ F_n` forces `3 ∣ n` and `3 ∣ F_n`
forces `4 ∣ n`. So a Fibonacci Pythagorean number `F_n` has `12 ∣ n`: this is `H1`.

`H2` is the open core: no `F_(12k)` is the area of an integer right triangle.
-/

namespace OMA.R_mse_5153990_R1

def H1 : Prop := ∀ n : ℕ, OMA.S_mse_5153990.IsPythagorean (Nat.fib n) → 12 ∣ n

def H2 : Prop := ∀ n : ℕ, 12 ∣ n → ¬ OMA.S_mse_5153990.IsPythagorean (Nat.fib n)
end OMA.R_mse_5153990_R1
-- STEP mse-5153990.R1.H1
example : OMA.R_mse_5153990_R1.H1 := by
  unfold OMA.R_mse_5153990_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-5153990.R1.H1
-- END mse-5153990.R1

-- BEGIN oeis-a000041.R1.H2.R1

/-!
# Divisibility and local growth of partition numbers
Credit: @witeg4. The nine seed weights and the interval-overlap method are
due to @EmadY in the parent reduction. A reproducible independent computation
on the problem board (note 134875) checks the finite construction to index 8192.
-/

namespace OMA.R_oeis_a000041_R1_H2_R1
open Finset

/-- An infinite divisibility antichain. Below the experimental cutoff each added
weight fits the accumulated total. Above it the requirement concerns only how
far apart successive indices are, independent of subset sums. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ, let w := fun i => OMA.S_oeis_a000041.a (f i) + 2
    StrictMono f ∧ (∀ i, 0 < f i) ∧ (∀ i j, i ≠ j → ¬ w i ∣ w j) ∧
    (∀ i < 9, w i = ([7,9,13,17,24,32,44,58,79] : List ℕ)[i]?.getD 0) ∧
    ∀ i, 8 ≤ i →
      if f i < 8191 then w (i+1) + 119 ≤ ∑ j ∈ range (i+1), w j
      else f (i+1) ≤ f i + Nat.sqrt (f i) / 2

/-- An analytic estimate on the ordinary partition function, independent
of divisibility or the choice of antichain. -/
def H2 : Prop :=
  ∀ k j : ℕ, 8191 ≤ k → k ≤ j → j ≤ k + Nat.sqrt k / 2 →
    OMA.S_oeis_a000041.a j + 2 ≤ 2 * (OMA.S_oeis_a000041.a k + 2)
end OMA.R_oeis_a000041_R1_H2_R1
-- STEP oeis-a000041.R1.H2.R1.H2
example : OMA.R_oeis_a000041_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a000041_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a000041.R1.H2.R1.H2
-- END oeis-a000041.R1.H2.R1

-- BEGIN oeis-a000041.R1.H2.R2

/-!
# Dyadic intervals of partition weights with no smaller partition-weight divisor

The finite witnesses in H1 can vary with their sum. A primitive weight in H2
can extend every one of those witnesses using only their upper weight bound.
Two such extensions per dyadic interval suffice to double the coverage.
-/

namespace OMA.R_oeis_a000041_R1_H2_R2

open Finset

/-- A finite starting interval, with all summands below the first dyadic band. -/
def H1 : Prop :=
  ∀ n : ℕ, 60 ≤ n → n ≤ 2 * 2^128 + 60 →
    ∃ s : Finset ℕ, (∀ v ∈ s, v < 2^128 ∧ ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2) ∧
      (∀ v ∈ s, ∀ w ∈ s, v ≠ w → ¬ v ∣ w) ∧ ∑ v ∈ s, v = n

/-- Pure divisibility and local density of weights, independent of subset sums. -/
def H2 : Prop :=
  let weight := fun v : ℕ => ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2
  let primitive := fun v : ℕ => weight v ∧ ∀ u, weight u → u < v → ¬ u ∣ v
  ∀ e : ℕ, 128 ≤ e → ∃ x y : ℕ, 2^e ≤ x ∧ x < y ∧ y < 2^(e+1) ∧ primitive x ∧ primitive y

private theorem extend {weight : ℕ → Prop} {cap top v next : ℕ}
    (pos : ∀ u, weight u → 0 < u)
    (hold : ∀ n, 60 ≤ n → n ≤ top → ∃ s : Finset ℕ,
      (∀ u ∈ s, u < cap ∧ weight u) ∧ (∀ u ∈ s, ∀ w ∈ s, u ≠ w → ¬ u ∣ w) ∧ ∑ u ∈ s, u = n)
    (hc : cap ≤ v) (hn : v < next) (fit : v + 59 ≤ top)
    (hv : weight v) (hp : ∀ u, weight u → u < v → ¬ u ∣ v) :
    ∀ n, 60 ≤ n → n ≤ top + v → ∃ s : Finset ℕ,
      (∀ u ∈ s, u < next ∧ weight u) ∧ (∀ u ∈ s, ∀ w ∈ s, u ≠ w → ¬ u ∣ w) ∧ ∑ u ∈ s, u = n := by
  intro n hlo hhi
  by_cases old : n ≤ top
  · obtain ⟨s, hs, ha, hsum⟩ := hold n hlo old
    exact ⟨s, fun u hu => ⟨by have := (hs u hu).1; omega, (hs u hu).2⟩, ha, hsum⟩
  · obtain ⟨s, hs, ha, hsum⟩ := hold (n-v) (by omega) (by omega)
    have lt : ∀ u ∈ s, u < v := fun u hu => lt_of_lt_of_le (hs u hu).1 hc
    have fresh : v ∉ s := fun h => (lt_irrefl v) (lt v h)
    refine ⟨insert v s, ?_, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hn, hv⟩
      · exact ⟨(lt u hu).trans hn, (hs u hu).2⟩
    · intro u hu w hw hne
      rcases mem_insert.mp hu with huv | hus
      · subst u
        obtain hwv | hws := mem_insert.mp hw
        · exact (hne hwv.symm).elim
        · exact fun h => (Nat.not_le_of_gt (lt w hws)) (Nat.le_of_dvd (pos w (hs w hws).2) h)
      · obtain hwv | hws := mem_insert.mp hw
        · rw [hwv]
          exact hp u (hs u hus).2 (lt u hus)
        · exact ha u hus w hws hne
    · rw [sum_insert fresh, hsum]
      omega
end OMA.R_oeis_a000041_R1_H2_R2
-- STEP oeis-a000041.R1.H2.R2.H1
example : OMA.R_oeis_a000041_R1_H2_R2.H1 := by
  unfold OMA.R_oeis_a000041_R1_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a000041.R1.H2.R2.H1
-- END oeis-a000041.R1.H2.R2

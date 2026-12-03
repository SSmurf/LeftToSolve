import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a097945

/-!
# OEIS A097945: `a(n) = μ(n) φ(n)`

Source: https://oeis.org/A097945
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n) = μ(n) φ(n)`, where `μ` is the Möbius function and `φ` is Euler's totient (offset 1:
`1, -1, -2, 0, -4, 2, -6, 0, 0, 4, …`). The entry states the conjecture:
`Σ_{n ≥ 1} μ(n)/φ(n) = Σ_{n ≥ 1} a(n)/φ(n)² = 0`. (It notes that `Σ μ(n)/φ(n)^s = 0` holds for
`s > 1`, where the series converges absolutely; the case `s = 1` is the conjecture.)

Conventions:
* `a(n)/φ(n)² = μ(n)/φ(n)` termwise, so the two series are the same. The series is not absolutely
  convergent, so its sum is the limit of the partial sums `Σ_{n=1}^{N} μ(n)/φ(n)` as `N → ∞`.
* `μ` is `ArithmeticFunction.moebius` and `φ` is `Nat.totient`.
-/

namespace OMA.S_oeis_a097945

open Filter Topology ArithmeticFunction

/-- The conjecture stated in the entry: the partial sums of `Σ μ(n)/φ(n)` tend to `0`. -/
theorem main : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) / n.totient)
    atTop (𝓝 0) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097945

-- END oeis-a097945

-- BEGIN oeis-a098016

/-!
# A098016: Indices x such that (1/4)(prime(x+1) + prime(x)) is prime

Source: https://oeis.org/A098016
Credit: @AkiRA-COM-FP

Formalizes the OEIS A098016 conjecture: for all `x`, the midpoint
`(1/2)(prime(x+1) + prime(x))` of two consecutive primes is never prime.
-/

namespace OMA.S_oeis_a098016

/-- The average of two consecutive primes is never a prime number. -/
theorem main :
    ∀ x : ℕ, ¬ ∃ q : ℕ, q.Prime ∧
      2 * q = Nat.nth Nat.Prime x + Nat.nth Nat.Prime (x + 1) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a098016

-- END oeis-a098016

-- BEGIN oeis-a098052

/-!
# A098052: Solid partitions of n extendable to a solid partition of n+1 in k+3 ways

Source: https://oeis.org/A098052
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

T(n, k) counts the solid partitions of n that can be extended to a solid partition of n+1
in exactly k+3 ways (k >= 1).
Conjecture: The first column T(n, 1) (solid partitions extendable in 4 ways) equals
A007426(n) = tau_4(n), the number of ordered 4-factorizations of n.
-/

namespace OMA.S_oeis_a098052

def IsSolidPartition (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  S.card = n ∧
  ∀ a b c d a' b' c' d', (a, b, c, d) ∈ S →
    a' ≤ a → b' ≤ b → c' ≤ c → d' ≤ d → (a', b', c', d') ∈ S

noncomputable def numExtensions (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  Set.ncard {T : Finset (ℕ × ℕ × ℕ × ℕ) | IsSolidPartition (n + 1) T ∧ S ⊆ T}

noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard {S : Finset (ℕ × ℕ × ℕ × ℕ) | IsSolidPartition n S ∧ numExtensions n S = k + 3}

noncomputable def tau4 (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ × ℕ |
    0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
    t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = n}

theorem main :
    ∀ n : ℕ, 1 ≤ n → T n 1 = tau4 n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a098052

-- END oeis-a098052

-- BEGIN oeis-a098151
namespace OMA.S_oeis_a098151
/-- Coefficients of the Ramanujan theta function phi(-x^d), d>0. -/
def weight (d n : ℕ) : ℚ :=
  if n=0 then 1 else
  let j:=Nat.sqrt (n/d)
  if d*j^2=n then 2*(-1)^j else 0

noncomputable def theta (d n:ℕ) : ℝ :=
  ∑' j:ℕ, (weight d j:ℝ)*(1/(n:ℝ))^j

/-- The published theta quotient for Chair's partition generating function at x=1/n. -/
noncomputable def value (n:ℕ) : ℝ := theta 3 n/theta 1 n

/-- Actual complete quotients. A vanishing fractional part terminates the simple CF. -/
noncomputable def complete (r:ℝ) : ℕ → Option ℝ
  | 0 => some r
  | i+1 => (complete r i).bind fun y => if Int.fract y=0 then none else some ((Int.fract y)⁻¹)

def EventualQP (f : ℕ → Option ℤ) : Prop :=
  ∃ (M : ℕ) (hM : 0 < M) (P : Fin M → Polynomial ℚ) (N : ℕ),
    ∀ m : ℕ, N ≤ m → ∃ z : ℤ, f m = some z ∧
      (z : ℚ) = (P ⟨m % M, Nat.mod_lt _ hM⟩).eval (m:ℚ)

def General : Prop := ∀ i:ℕ, ∀ b:Fin 2,
  EventualQP fun m=>(complete (value (2*m+b.val)) i).map Int.floor

def Statement : Prop := General ∧ ∀ (m : ℕ), 2 ≤ m →
  (complete (value (2*m)) 4).map Int.floor = some ((2*(m:ℤ)+1)*(m-1)) ∧
  (complete (value (2*m)) 6).map Int.floor = some ((2*(m:ℤ)+1)*(2*m^2+1))

theorem main : Statement := by (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))
end OMA.S_oeis_a098151

-- END oeis-a098151

-- BEGIN oeis-a098274

/-!
# OEIS A098274: Apéry-type supercongruences for Sum C(n,k)^2 C(n+k,n) C(n+2k,n)

Source: https://oeis.org/A098274
Credit: @sntntHb

A098274: `a(n) = Sum_{k = 0..n} C(n, k)^2*C(n+k, n)*C(n+2*k, n)`.

Peter Bala (Oct 05 2026): the two types of Apéry numbers, A005258 and A005259, satisfy the pair
of supercongruences `u(n*p^r) == u(n*p^(r-1)) (mod p^(3*r))` and
`u(n*p^r - 1) == u(n*p^(r-1) - 1) (mod p^(3*r))` for all primes `p >= 5` and all positive integers
`n` and `r`. We conjecture that the present sequence satisfies the same pair of
supercongruences.

Formalized: `a` is defined by the displayed sum over `ℕ`, and `main` states both congruences for
`a`, for every prime `p >= 5` and all `n, r >= 1` (with `n*p^r - 1` and `n*p^(r-1) - 1` positive,
so natural subtraction is harmless).
-/

namespace OMA.S_oeis_a098274

/-- `a(n) = Sum_{k = 0..n} C(n, k)^2*C(n+k, n)*C(n+2*k, n)`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (n + k).choose n * (n + 2 * k).choose n

theorem main :
    ∀ p n r : ℕ, p.Prime → 5 ≤ p → 0 < n → 0 < r →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] ∧
      a (n * p ^ r - 1) ≡ a (n * p ^ (r - 1) - 1) [MOD p ^ (3 * r)] := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a098274

-- END oeis-a098274

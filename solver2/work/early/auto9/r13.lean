import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a096427

/-!
# A096427: Decimal expansion of 1/(sqrt(2)*G), where G is Gauss's constant A014549.

Source: https://oeis.org/A096427
Credit: @marcusbuffett

Gauss's constant (A014549) is G = 1 / agm(1, sqrt 2), the reciprocal of the arithmetic-geometric
mean of 1 and sqrt 2; the constant of this entry is C = 1 / (sqrt(2) * G) = 0.8472130847...
In the formula section of A096427, Peter Bala (Feb 26 2019) lists
  C = (1/sqrt(2)) * 1/( Sum_{n = -oo..oo} (-1)^n*exp(-Pi*n^2) )^2
and writes:
  Conjecturally, C = (1/sqrt(2)) * 1/( Sum_{n = -oo..oo} exp(-Pi*(n+1/2)^2) )^2.
The entry also records the conjecture (Simon Plouffe):
  Equals Sum_{k>=0} A004403(k) / exp(k*Pi).

A004403 is the expansion of 1 / theta_3(x)^2 with theta_3(x) = Sum_{m in ℤ} x^(m^2) =
1 + 2 * Sum_{m >= 1} x^(m^2) (offset 0, data 1, -4, 12, -32, 76, -168, ...). The coefficients
of theta_3 and theta_3^2 are defined as in the formalization of https://oeis.org/A004405 (the
expansion of 1 / theta_3^4), those of 1 / theta_3^2 recursively. `NNReal.agm` is Mathlib's
arithmetic-geometric mean. Both conjectures are stated; the second as `HasSum`, so it also
asserts that the series converges.
-/

namespace OMA.S_oeis_a096427

open Classical

/-- Gauss's constant A014549: G = 1 / agm(1, sqrt 2). -/
noncomputable def gauss : ℝ := 1 / (NNReal.agm 1 (NNReal.sqrt 2) : ℝ)

/-- A096427: C = 1 / (sqrt(2) * G). -/
noncomputable def C : ℝ := 1 / (Real.sqrt 2 * gauss)

/-- Coefficient of x^n in theta_3(x) = 1 + 2 * Sum_{m >= 1} x^(m^2). -/
noncomputable def theta3Coeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else if IsSquare n then 2 else 0

/-- Coefficient of x^n in theta_3(x)^2. -/
noncomputable def r2 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), theta3Coeff k * theta3Coeff (n - k)

/-- A004403(n): coefficient of x^n in 1 / theta_3(x)^2, defined recursively since r2 0 = 1. -/
noncomputable def A004403 : ℕ → ℤ
  | 0 => 1
  | n + 1 => - ∑ k : Fin (n + 1), A004403 k.1 * r2 (n + 1 - k.1)

/-- Bala's and Plouffe's conjectures for C = 1 / (sqrt(2) * G). -/
theorem main :
    C = (1 / Real.sqrt 2) * (1 / (∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2)) ^ 2) ∧
    HasSum (fun k : ℕ => (A004403 k : ℝ) / Real.exp ((k : ℝ) * Real.pi)) C := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096427

-- END oeis-a096427

-- BEGIN oeis-a096471

/-!
# A096471: Mathar's recurrence

Source: https://oeis.org/A096471
Credit: @ivillar

Status: recorded in the entry as a conjecture; no proof or verification is noted there.

A096471 (offset 2): number of degree-n permutations with exactly one even cycle;
data 1, 3, 12, 60, 345, 2415, 18480, 166320, 1596105, 17557155, 202951980, 2638375740, ...

Conjecture (R. J. Mathar, Jul 06 2023): D-finite with recurrence
a(n) -3*a(n-1) +(-2*n^2+8*n-3)*a(n-2) +(n-2)*(4*n-15)*a(n-3) +(n-3)*(n^3-9*n^2+22*n-7)*a(n-4)
-(n-3)*(n-4)*(n-5)^2*a(n-5) = 0.

Formalization: the entry gives the e.g.f. -1/2*((1+x)/(1-x))^(1/2)*log(1-x^2), and this is used as the definition
here. S is the formal power series over ℚ with S^2*(1-x) = 1+x and constant term 1, that is
S = ((1+x)/(1-x))^(1/2) (the constant term selects the branch of the square root); L is the formal
power series with zero constant term and (1-x^2)*L' = -2*x, that is L = log(1-x^2) (these two
conditions determine L); and the e.g.f. G is determined by 2*G = -S*L;
a(n) = n! [x^n] G, which is 0 for n < 2. The sequence has offset 2 and the recurrence involves a(n-5), so
every index is at least the offset for n ≥ 7. `main` is stated for n ≥ 5, with a(0) = a(1) = 0 as given
by the e.g.f.; this includes every n ≥ 7. It is checked by the data, for example at n = 5: (1)*(60) + (-3)*(12) + (-13)*(3) + (15)*(1) + (6)*(0) + (0)*(0) = 0.
-/

namespace OMA.S_oeis_a096471

open PowerSeries

/-- The sequence with exponential generating function G: a(n) = n! [x^n] G. -/
noncomputable def a (G : ℚ⟦X⟧) (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n G

/-- Mathar's conjectured recurrence for A096471 (a(n) = n! [x^n] G), for n ≥ 5. -/
theorem main : ∀ S L G : ℚ⟦X⟧, S ^ 2 * (1 - X) = 1 + X →
    coeff 0 S = 1 →
    coeff 0 L = 0 →
    (1 - X ^ 2) * derivative ℚ L = -(2 * X) →
    2 * G = -(S * L) →
    ∀ n : ℕ, 5 ≤ n →
      (1) * a G n + (-3) * a G (n - 1) +
        (-3 + 8 * (n : ℚ) - 2 * (n : ℚ) ^ 2) * a G (n - 2) + (30 - 23 * (n : ℚ) + 4 * (n : ℚ) ^ 2) * a G (n - 3) +
        (21 - 73 * (n : ℚ) + 49 * (n : ℚ) ^ 2 - 12 * (n : ℚ) ^ 3 + (n : ℚ) ^ 4) * a G (n - 4) + (-300 + 295 * (n : ℚ) - 107 * (n : ℚ) ^ 2 + 17 * (n : ℚ) ^ 3 - (n : ℚ) ^ 4) * a G (n - 5) = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096471

-- END oeis-a096471

-- BEGIN oeis-a096597

/-!
# A096597: Plane partitions of n whose 3D Ferrers plot just fits inside an m x m x m box

Source: https://oeis.org/A096597
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Triangle read by rows: T(n, m) = number of plane partitions of n whose 3-dimensional
Ferrers plot just fits inside an m x m x m box.
Conjecture: The last floor(n/2) terms of each row read backwards are 3*A091360
(three times the partial sums of A000219, the number of plane partitions).
-/

namespace OMA.S_oeis_a096597

def IsPlanePartition (n : ℕ) (π : ℕ × ℕ → ℕ) : Prop :=
  (∀ i j, (n ≤ i ∨ n ≤ j) → π (i, j) = 0) ∧
  (∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ → π (i₂, j₂) ≤ π (i₁, j₁)) ∧
  (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, π (i, j)) = n

def FitsInBox (m : ℕ) (π : ℕ × ℕ → ℕ) : Prop :=
  (∀ i j, π (i, j) ≤ m) ∧
  (∀ i j, (m ≤ i ∨ m ≤ j) → π (i, j) = 0)

noncomputable def numPlanePartitions (n : ℕ) : ℕ :=
  Set.ncard {π : ℕ × ℕ → ℕ | IsPlanePartition n π}

noncomputable def T (n m : ℕ) : ℕ :=
  Set.ncard {π : ℕ × ℕ → ℕ | IsPlanePartition n π ∧ FitsInBox m π ∧ ¬ FitsInBox (m - 1) π}

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k < n / 2 →
      T n (n - k) = 3 * ∑ j ∈ Finset.range (k + 1), numPlanePartitions j := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096597

-- END oeis-a096597

-- BEGIN oeis-a096913

/-!
# A096913: Numbers k such that (largest digit of k)^(smallest digit of k) + k is a square.

Source: https://oeis.org/A096913
Credit: @darealpandaboi

Conjecture: 0 and 3844 are the only squares in this sequence.

Translation notes.
* The decimal digits of k are Nat.digits 10 k, except that 0 has the single digit 0
  (Nat.digits 10 0 is empty). For 0 this gives 0^0 + 0 = 1, a square, so 0 is a term (a(1) = 0).
* This reproduces the listed data (checked by computer). Among squares k = r^2 with r < 40000
  only 0 and 3844 = 62^2 are terms (8^3 + 3844 = 4356 = 66^2).
-/

namespace OMA.S_oeis_a096913

/-- The decimal digits of k, with 0 having the single digit 0. -/
def ds (k : ℕ) : List ℕ := if k = 0 then [0] else Nat.digits 10 k

/-- k is a term: (largest digit)^(smallest digit) + k is a perfect square. -/
def IsTerm (k : ℕ) : Prop :=
  IsSquare ((ds k).foldr max 0 ^ (ds k).foldr min 9 + k)

theorem main : {k : ℕ | IsSquare k ∧ IsTerm k} = {0, 3844} := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096913

-- END oeis-a096913

-- BEGIN oeis-a096969

/-!
# A096969: numberings of the n X n grid by 1, 2, ..., n^2 with successive integers in adjacent cells

Source: https://oeis.org/A096969

A096969(n) (offset 1) is the number of ways to number the cells of an `n × n` square grid with
`1, 2, 3, …, n²` so that successive integers are in horizontally or vertically adjacent cells,
i.e. the number of directed Hamiltonian paths in the `n × n` grid graph
(1, 8, 40, 552, 8648, 458696, …).

Conjecture (Nicolas Bělohoubek, Jun 12 2022):
*Limit_{n->oo} log_(n+1)!(a(n+1)) - log_n!(a(n)) = c, where 0.09 < c < 0.11.*

Conventions:
* `log_m!(x)` is the logarithm of `x` to base `m!`, `Real.logb`.
* A numbering is a bijection `f : Fin (n²) ≃ Fin n × Fin n` (number `i + 1` goes to cell `f i`);
  cells are adjacent when they agree in one coordinate and differ by one in the other.
* The conjecture is stated as written: the limit exists and lies strictly between 0.09 and 0.11.
  The values of `a` at small `n` (where `logb` to base `1! = 1` is degenerate) do not matter.

What is known: the terms are known up to n = 15 or so; no limit statement of this kind is known.
-/

namespace OMA.S_oeis_a096969

open Filter Topology

/-- Two cells of the `n × n` grid are horizontally or vertically adjacent. -/
def GridAdj (n : ℕ) (p q : Fin n × Fin n) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

instance (n : ℕ) : DecidableRel (GridAdj n) := fun _ _ => by unfold GridAdj; infer_instance

/-- A096969(n): numberings of the `n × n` grid by `1, …, n²` (here `0, …, n² - 1`) in which
successive numbers occupy adjacent cells. -/
def a (n : ℕ) : ℕ :=
  Fintype.card {f : Fin (n ^ 2) ≃ Fin n × Fin n //
    ∀ i j : Fin (n ^ 2), j.val = i.val + 1 → GridAdj n (f i) (f j)}

theorem main : ∃ c : ℝ, 0.09 < c ∧ c < 0.11 ∧
    Tendsto (fun n : ℕ => Real.logb ((n + 1).factorial : ℝ) (a (n + 1)) -
      Real.logb (n.factorial : ℝ) (a n)) atTop (𝓝 c) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096969

-- END oeis-a096969

import Mathlib
import FormalConjectures.GreensOpenProblems.«14»
import FormalConjectures.GreensOpenProblems.«17»
import FormalConjectures.GreensOpenProblems.«21»
import FormalConjectures.GreensOpenProblems.«24»
import FormalConjectures.GreensOpenProblems.«26»
import FormalConjectures.GreensOpenProblems.«36»
import FormalConjectures.GreensOpenProblems.«37»
import FormalConjectures.GreensOpenProblems.«40»
import FormalConjectures.GreensOpenProblems.«4»
set_option maxHeartbeats 40000

-- BEGIN Green14.green_14_polynomial_k_eq_3.R1
section

/-! No polynomial growth for W(3, r), from Green's superpolynomial lower bound. Green,
New lower bounds for van der Waerden numbers (2021), proves that W(3, r) is at least of
order exp (c (log r)^(4/3 - o(1))). A bound of this shape is not O(r^d) for any d, which
is a statement about real functions only, so a polynomial bound for W(3, r) would
contradict it by transitivity. -/

namespace OMA.R_Green14_green_14_polynomial_k_eq_3_R1
open Filter Topology

/-- Green's lower bound for W(3, r). -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∃ (o : ℕ → ℝ) (_ : Tendsto o atTop (𝓝 0)),
  (fun (r : ℕ) => Real.exp (c * (Real.log r) ^ (4 / 3 - o r))) =O[atTop]
    fun r => (Green14.W 3 r : ℝ)

/-- A function of the shape exp (c (log r)^(4/3 - o(1))) is not polynomially bounded. -/
def H2 : Prop := ∀ c : ℝ, 0 < c → ∀ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) → ∀ d : ℕ,
  ¬ (fun (r : ℕ) => Real.exp (c * (Real.log r) ^ (4 / 3 - o r))) =O[atTop]
    fun (r : ℕ) => (r : ℝ) ^ d
end OMA.R_Green14_green_14_polynomial_k_eq_3_R1
end
-- STEP Green14.green_14_polynomial_k_eq_3.R1.H1
example : OMA.R_Green14_green_14_polynomial_k_eq_3_R1.H1 := by
  unfold OMA.R_Green14_green_14_polynomial_k_eq_3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green14.green_14_polynomial_k_eq_3.R1.H1
-- STEP Green14.green_14_polynomial_k_eq_3.R1.H2
example : OMA.R_Green14_green_14_polynomial_k_eq_3_R1.H2 := by
  unfold OMA.R_Green14_green_14_polynomial_k_eq_3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green14.green_14_polynomial_k_eq_3.R1.H2
-- END Green14.green_14_polynomial_k_eq_3.R1

-- BEGIN Green14.green_14_quadratic.R1
section

/-! W(3, r) is not O(r^2), from Green's superpolynomial lower bound. Green,
New lower bounds for van der Waerden numbers (2021), proves that W(3, r) is at least of
order exp (c (log r)^(4/3 - o(1))). A bound of this shape is not O(r^d) for any d, which
is a statement about real functions only, so a quadratic bound for W(3, r) would
contradict it by transitivity. -/

namespace OMA.R_Green14_green_14_quadratic_R1
open Filter Topology

/-- Green's lower bound for W(3, r). -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∃ (o : ℕ → ℝ) (_ : Tendsto o atTop (𝓝 0)),
  (fun (r : ℕ) => Real.exp (c * (Real.log r) ^ (4 / 3 - o r))) =O[atTop]
    fun r => (Green14.W 3 r : ℝ)

/-- A function of the shape exp (c (log r)^(4/3 - o(1))) is not polynomially bounded. -/
def H2 : Prop := ∀ c : ℝ, 0 < c → ∀ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) → ∀ d : ℕ,
  ¬ (fun (r : ℕ) => Real.exp (c * (Real.log r) ^ (4 / 3 - o r))) =O[atTop]
    fun (r : ℕ) => (r : ℝ) ^ d
end OMA.R_Green14_green_14_quadratic_R1
end
-- STEP Green14.green_14_quadratic.R1.H1
example : OMA.R_Green14_green_14_quadratic_R1.H1 := by
  unfold OMA.R_Green14_green_14_quadratic_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green14.green_14_quadratic.R1.H1
-- STEP Green14.green_14_quadratic.R1.H2
example : OMA.R_Green14_green_14_quadratic_R1.H2 := by
  unfold OMA.R_Green14_green_14_quadratic_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green14.green_14_quadratic.R1.H2
-- END Green14.green_14_quadratic.R1

-- BEGIN Green17.green_17.variants.exponential.R1
section

-- Reduction Green17.green_17.variants.exponential.R1 of Green's Problem 17, exponential density
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Green 17 with exponential density: infinitely many dimensions are enough

A restricted progression in `𝔽₃ n` is a triple `x, x + d, x + 2d` with `d` a nonzero vector in
`{0, 1} ^ n`. The target asks for a constant `0 < c < 1` such that, for all large `n`, every set
`A` in `𝔽₃ n` with `(1 - c) ^ n * 3 ^ n ≤ A.card` contains a restricted progression.

* `H1` says that sets with no restricted progression can be multiplied: from such sets in `𝔽₃ m`
  and `𝔽₃ n` we get one in `𝔽₃ (m + n)` whose size is the product. This is elementary. Take the
  product set. A nonzero `d` in `{0, 1} ^ (m + n)` is nonzero on one of the two blocks, and the
  restriction to that block is a restricted progression there.
* `H2` is the open core: the bound of the target with some constant `c`, but only for infinitely
  many `n`. It is a formal consequence of the target.

`main` is the product (tensor power) trick. Let `A` in `𝔽₃ n` have no restricted progression and
size at least `((1 - c / 2) * 3) ^ n`, with `n ≥ 1`. By `H1`, for every `N` there is such a set in
`𝔽₃ N` of size `A.card ^ (N / n)`: take the power `N / n` and pad with `N % n` constant
coordinates. For large `N` this size is at least `((1 - c) * 3) ^ N`, which contradicts `H2` at a
large `N` from its infinite set. So the target holds with `c / 2`, for all `n ≥ 1`.

Hence the target is equivalent to `sup_n (maxFree n) ^ (1 / n) < 3`, and a proof may use any
infinite set of dimensions, for example the powers of two.

Source: B. Green, *100 open problems*, Problem 17.
-/

open Filter

namespace OMA.R_Green17_green_17_variants_exponential_R1

/-- Sets with no restricted progression can be multiplied. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (A : Finset (𝔽₃ m)) (B : Finset (𝔽₃ n)),
    ¬ Green17.HasRestrictedAP A → ¬ Green17.HasRestrictedAP B →
    ∃ C : Finset (𝔽₃ (m + n)), C.card = A.card * B.card ∧ ¬ Green17.HasRestrictedAP C

/-- The exponential bound holds for infinitely many dimensions. This is the open core. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ᶠ n : ℕ in atTop, ∀ A : Finset (𝔽₃ n),
    (1 - c) ^ n * 3 ^ n ≤ (A.card : ℝ) → Green17.HasRestrictedAP A

/-- A one-point set has no restricted progression. -/
lemma singleton_free (r : ℕ) :
    ∃ C : Finset (𝔽₃ r), C.card = 1 ∧ ¬ Green17.HasRestrictedAP C := by
  refine ⟨{0}, Finset.card_singleton _, ?_⟩
  rintro ⟨x, d, hd, -, hx, hxd, -⟩
  rw [Finset.mem_singleton] at hx hxd
  apply hd
  rw [hx, zero_add] at hxd
  exact hxd

/-- Padding: a progression-free set in `𝔽₃ a` gives one of the same size in `𝔽₃ (a + b)`. -/
lemma pad_free (h1 : H1) (a b N : ℕ) (hN : a + b = N) (C : Finset (𝔽₃ a))
    (hC : ¬ Green17.HasRestrictedAP C) :
    ∃ E : Finset (𝔽₃ N), E.card = C.card ∧ ¬ Green17.HasRestrictedAP E := by
  subst hN
  obtain ⟨D, hD, hDfree⟩ := singleton_free b
  obtain ⟨E, hE, hEfree⟩ := h1 a b C D hC hDfree
  exact ⟨E, by rw [hE, hD, mul_one], hEfree⟩

/-- Powers: a progression-free set in `𝔽₃ n` gives one of size `A.card ^ k` in `𝔽₃ (n * k)`. -/
lemma pow_free (h1 : H1) (n : ℕ) (A : Finset (𝔽₃ n)) (hA : ¬ Green17.HasRestrictedAP A) :
    ∀ k N : ℕ, N = n * k →
      ∃ C : Finset (𝔽₃ N), C.card = A.card ^ k ∧ ¬ Green17.HasRestrictedAP C := by
  intro k
  induction k with
  | zero =>
    intro N _
    obtain ⟨C, hC, hfree⟩ := singleton_free N
    exact ⟨C, by rw [hC, pow_zero], hfree⟩
  | succ k ih =>
    intro N hN
    obtain ⟨C, hC, hfree⟩ := ih (n * k) rfl
    obtain ⟨D, hD, hDfree⟩ := h1 (n * k) n C A hfree hA
    have e : n * k + n = N := by rw [hN, Nat.mul_succ]
    subst e
    exact ⟨D, by rw [hD, hC, pow_succ], hDfree⟩

/-- The gain of the power beats the loss from padding once `N` is large. -/
lemma growth (u v : ℝ) (hv : 0 < v) (hv3 : v ≤ 3) (huv : v < u) (n : ℕ) (hn : 1 ≤ n) :
    ∃ K : ℕ, ∀ N : ℕ, K * n ≤ N → v ^ N ≤ (u ^ n) ^ (N / n) := by
  have hq : 1 < u / v := (one_lt_div hv).mpr huv
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((3 : ℝ) ^ n) hq
  refine ⟨K, fun N hN => ?_⟩
  have hk : K ≤ N / n := (Nat.le_div_iff_mul_le (by omega)).mpr hN
  have hk' : K ≤ n * (N / n) := le_trans hk (Nat.le_mul_of_pos_left _ (by omega))
  have e : n * (N / n) + N % n = N := Nat.div_add_mod N n
  have hr : N % n < n := Nat.mod_lt _ (by omega)
  have h1 : v ^ (N % n) ≤ (u / v) ^ (n * (N / n)) := by
    calc v ^ (N % n) ≤ 3 ^ (N % n) := pow_le_pow_left₀ hv.le hv3 _
      _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hr.le
      _ ≤ (u / v) ^ K := hK.le
      _ ≤ (u / v) ^ (n * (N / n)) := pow_le_pow_right₀ hq.le hk'
  have h2 : v ^ (n * (N / n)) * (u / v) ^ (n * (N / n)) = u ^ (n * (N / n)) := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc v ^ N = v ^ (n * (N / n)) * v ^ (N % n) := by rw [← pow_add, e]
    _ ≤ v ^ (n * (N / n)) * (u / v) ^ (n * (N / n)) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hv.le _)
    _ = u ^ (n * (N / n)) := h2
    _ = (u ^ n) ^ (N / n) := pow_mul u n (N / n)
end OMA.R_Green17_green_17_variants_exponential_R1
end
-- STEP Green17.green_17.variants.exponential.R1.H1
example : OMA.R_Green17_green_17_variants_exponential_R1.H1 := by
  unfold OMA.R_Green17_green_17_variants_exponential_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green17.green_17.variants.exponential.R1.H1
-- END Green17.green_17.variants.exponential.R1

-- BEGIN Green21.green_21.R1
section

/-!
# Green's Problem 21 (Rado's boundedness conjecture): split off equations in at most two variables

With at most two variables the boundedness is elementary. One coefficient: `a x = 0` has no
positive solution. Two coefficients `a₁, a₂` failing Rado's condition: if they have the same sign
there is no positive solution; otherwise every solution satisfies `|a₁| x = |a₂| y` with
`|a₁| ≠ |a₂|`, so for a prime `ℓ` whose exponents in `|a₁|` and `|a₂|` differ by `e > 0`, the
`ℓ`-adic valuations of `x` and `y` differ by exactly `e`, and colouring `n` by the parity of
`v_ℓ(n) / e` leaves no monochromatic solution. So two colours always suffice (H1).
H2 is the remaining problem for `k ≥ 3`: `k = 3` is the Fox–Kleitman theorem, `k ≥ 4` is open.
-/

-- Credit: @dogaozden

namespace OMA.R_Green21_green_21_R1

open Green21

/-- Equations in at most two variables that fail Rado's condition need at most two colours. -/
def H1 : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℤ), k ≤ 2 → ¬ RadoCondition a → minColours a ≤ 2

/-- Rado's boundedness conjecture for three or more variables. -/
def H2 : Prop :=
  ∃ B : ℕ → ℕ, ∀ (k : ℕ) (a : Fin k → ℤ), 3 ≤ k → ¬ RadoCondition a → minColours a ≤ B k
end OMA.R_Green21_green_21_R1
end
-- STEP Green21.green_21.R1.H1
example : OMA.R_Green21_green_21_R1.H1 := by
  unfold OMA.R_Green21_green_21_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green21.green_21.R1.H1
-- END Green21.green_21.R1

-- BEGIN Green24.variants.conjecture.R1
section

/-!
# Green 24: the constant `γ = 1/3` as an upper and a lower bound

`max013AffineTranslates n` is the largest number of pairs `(x, y)` of distinct elements of an
`n`-element set `A ⊆ ℤ` with `x + 3 (y - x) ∈ A`. Equivalently it counts the solutions of
`2 u + w = 3 v` in `A` with `u ≠ v`: the point `v` cuts the segment from `u` to `w` in the ratio
`1 : 2`. The constant `γ` is the upper limit of `max013AffineTranslates n / n ^ 2`.

* `H1` is the upper bound `γ ≤ 1/3`. This is the open part: it is the discrete analogue, for
  the equation `2 u + w = 3 v`, of the rearrangement inequality that gives `1/3` for subsets of
  the real line.
* `H2` is the lower bound `1/3 ≤ γ`, from intervals. In `{0, …, 3m - 1}` every ordered pair
  `(u, w)` of distinct elements in the same residue class modulo `3` gives a solution, and
  there are `3 m (m - 1)` such pairs. This improves the bound `1/12` of
  `Green24.variants.lower_HL` to the conjectured value.

Remark, not formalized here: for a set `a_1 < … < a_n`, a fixed middle element `a_j` is the
point `v` of at most `min (j - 1, n - j)` solutions with `u < v` and as many with `u > v`,
which gives `γ ≤ 1/2`.
-/

namespace OMA.R_Green24_variants_conjecture_R1

/-- The open upper bound. -/
def H1 : Prop := Green24.variants.gamma ≤ 1 / 3

/-- The lower bound from intervals. -/
def H2 : Prop := (1 : ℝ) / 3 ≤ Green24.variants.gamma
end OMA.R_Green24_variants_conjecture_R1
end
-- STEP Green24.variants.conjecture.R1.H2
example : OMA.R_Green24_variants_conjecture_R1.H2 := by
  unfold OMA.R_Green24_variants_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green24.variants.conjecture.R1.H2
-- END Green24.variants.conjecture.R1

-- BEGIN Green26.green_26.variants.open.R1
section

-- Reduction Green26.green_26.variants.open.R1 of the additive basis conjecture over F_p
-- Source: N. Alon, N. Linial, R. Meshulam, Additive bases of vector spaces over prime fields,
-- J. Combin. Theory Ser. A 57 (1991), 203-210, Section 3.
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The additive basis conjecture from the permanent conjecture of Alon, Linial and Meshulam

The target asks, for every prime `p`, for a constant `C` such that any `C` cubes in `𝔽 p n`
sum to the whole space. The route is the one of Alon, Linial and Meshulam [ALM91, Section 3]:

* `H1` (Yu 2025): four cubes suffice in `𝔽₃ n`. This is the statement of
  `Green26.green_26.variants.yu25`, which is known.
* `H2` (the permanent conjecture of [ALM91], for `p ≥ 5`): among the columns of `C` invertible
  `n × n` matrices over `ZMod p` one can choose `(p - 1) n` distinct columns such that `p - 1`
  stacked copies of the chosen `n × (p - 1) n` matrix have a nonzero permanent. This is the open
  core.
* `H3` (the permanent lemma of Alon): if a square matrix `M` over a field has a nonzero permanent,
  then for every vector `b` there is a `0`-`1` vector `x` such that `M x` differs from `b` in
  every coordinate. It follows from the Combinatorial Nullstellensatz.

`main` treats `p = 2` directly (a cube is the whole space) and `p = 3` with `H1`. For `p ≥ 5` it
applies `H3` to the stacked matrix of `H2`. Row `(k, r)` forbids the value `v r + (k + 1)`, so
the `p - 1` copies of row `r` forbid every value except `v r`. The `0`-`1` vector then writes `v`
as a sum of one point from each cube.
-/

namespace OMA.R_Green26_green_26_variants_open_R1

open scoped Pointwise

/-- Yu 2025: any four cubes in `𝔽₃ n` sum to the whole space. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ A : Fin 4 → Set (𝔽₃ n), (∀ i, Green26.IsCube (A i)) → ∑ i, A i = Set.univ

/-- The permanent conjecture of Alon, Linial and Meshulam for primes `p ≥ 5`. The embedding `σ`
chooses `(p - 1) n` distinct columns of the block matrix `[B 0, …, B (C - 1)]`, and the matrix
below consists of `p - 1` stacked copies of the chosen columns. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ C : ℕ, ∀ n : ℕ,
    ∀ B : Fin C → Matrix (Fin n) (Fin n) (ZMod p), (∀ i, IsUnit (B i).det) →
      ∃ σ : Fin (p - 1) × Fin n ↪ Fin C × Fin n,
        (Matrix.of fun r c : Fin (p - 1) × Fin n => B (σ c).1 r.2 (σ c).2).permanent ≠ 0

/-- The permanent lemma of Alon: a square matrix with nonzero permanent over a field misses any
prescribed vector in every coordinate at some `0`-`1` vector. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F),
    M.permanent ≠ 0 → ∀ b : ι → F,
      ∃ x : ι → F, (∀ j, x j = 0 ∨ x j = 1) ∧ ∀ i, M.mulVec x i ≠ b i

/-- Every element of `ZMod 2` is `0` or `1`. -/
lemma zmod_two_cases : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide

/-- Over `ZMod 2` the standard cube is the whole space. -/
lemma standardCube_two [Fact (Nat.Prime 2)] (n : ℕ) :
    Green26.StandardCube (p := 2) n = Set.univ :=
  Set.eq_univ_of_forall fun x i => zmod_two_cases (x i)

/-- The case `p ≥ 5` of the target, from `H2` and `H3`. -/
lemma large_prime (h2 : H2) (h3 : H3) (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    ∃ C, ∀ n, ∀ A : Fin C → Set (𝔽 p n), (∀ i, Green26.IsCube (A i)) → ∑ i, A i = Set.univ := by
  classical
  have hprime : p.Prime := hp.out
  have : NeZero p := ⟨hprime.ne_zero⟩
  obtain ⟨C, hC⟩ := h2 p hprime h5
  refine ⟨C, fun n A hA => ?_⟩
  choose φ hφ using hA
  let B : Fin C → Matrix (Fin n) (Fin n) (ZMod p) :=
    fun i => LinearMap.toMatrix' (φ i : 𝔽 p n →ₗ[ZMod p] 𝔽 p n)
  have hB : ∀ i, IsUnit (B i).det := by
    intro i
    apply Matrix.isUnit_det_of_right_inverse
      (B := LinearMap.toMatrix' ((φ i).symm : 𝔽 p n →ₗ[ZMod p] 𝔽 p n))
    rw [← LinearMap.toMatrix'_comp]
    simp
  obtain ⟨σ, hσ⟩ := hC n B hB
  refine Set.eq_univ_of_forall fun v => ?_
  rw [Set.mem_fintype_sum]
  obtain ⟨x, hx01, hx⟩ := h3 (ZMod p) (Fin (p - 1) × Fin n) _ hσ
    (fun kr => v kr.2 + ((kr.1.val + 1 : ℕ) : ZMod p))
  -- the `p - 1` copies of row `r` force coordinate `r` to equal `v r`
  have hy : ∀ r, ∑ c, B (σ c).1 r (σ c).2 * x c = v r := by
    intro r
    by_contra hne
    have hd0 : ∑ c, B (σ c).1 r (σ c).2 * x c - v r ≠ 0 := sub_ne_zero.mpr hne
    have hval : 0 < (∑ c, B (σ c).1 r (σ c).2 * x c - v r).val := (ZMod.val_pos).mpr hd0
    have hlt : (∑ c, B (σ c).1 r (σ c).2 * x c - v r).val < p := ZMod.val_lt _
    have hk : (∑ c, B (σ c).1 r (σ c).2 * x c - v r).val - 1 < p - 1 := by omega
    apply hx (⟨(∑ c, B (σ c).1 r (σ c).2 * x c - v r).val - 1, hk⟩, r)
    show ∑ c, B (σ c).1 r (σ c).2 * x c
      = v r + (((∑ c, B (σ c).1 r (σ c).2 * x c - v r).val - 1 + 1 : ℕ) : ZMod p)
    rw [Nat.sub_add_cancel hval, ZMod.natCast_zmod_val]
    ring
  -- spread the chosen columns over the `C` cubes
  let w : Fin C × Fin n → ZMod p := fun q => ∑ c, if σ c = q then x c else 0
  have hw01 : ∀ q, w q = 0 ∨ w q = 1 := by
    intro q
    by_cases hq : ∃ c₀, σ c₀ = q
    · obtain ⟨c₀, rfl⟩ := hq
      have hwc : w (σ c₀) = x c₀ := by
        simp only [w, σ.injective.eq_iff]
        simp
      rw [hwc]
      exact hx01 c₀
    · left
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg (fun h => hq ⟨c, h⟩)]
  refine ⟨fun i => φ i (fun j => w (i, j)), fun i => ?_, ?_⟩
  · rw [hφ i]
    exact ⟨fun j => w (i, j), fun j => hw01 (i, j), rfl⟩
  · funext r
    rw [← hy r, Finset.sum_apply]
    have key : ∀ i, φ i (fun j => w (i, j)) r = ∑ j, B i r j * w (i, j) := by
      intro i
      exact (congrFun (LinearMap.toMatrix'_mulVec (φ i : 𝔽 p n →ₗ[ZMod p] 𝔽 p n)
        (fun j => w (i, j))) r).symm
    simp_rw [key]
    rw [← Fintype.sum_prod_type']
    simp only [w, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp
end OMA.R_Green26_green_26_variants_open_R1
end
-- STEP Green26.green_26.variants.open.R1.H1
example : OMA.R_Green26_green_26_variants_open_R1.H1 := by
  unfold OMA.R_Green26_green_26_variants_open_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green26.green_26.variants.open.R1.H1
-- STEP Green26.green_26.variants.open.R1.H3
example : OMA.R_Green26_green_26_variants_open_R1.H3 := by
  unfold OMA.R_Green26_green_26_variants_open_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green26.green_26.variants.open.R1.H3
-- END Green26.green_26.variants.open.R1

-- BEGIN Green36.green_36.R1
section

-- Reduction Green36.green_36.R1 of Ben Green's Open Problem 36
-- Credit: @Oceanswave

/-!
# Sumset-Cardinality Lower-Bound Elimination & Rational Precision for Green's Problem 36

Reduces Ben Green's Open Problem 36 (existence for every `ε > 0` of arbitrarily large `n`, a finite
abelian group `H` with `n^(2-ε) ≤ |H| ≤ n^(2+ε)`, and `A_i, B_i ⊆ H` with `|A_i||B_i| ≥ n^(2-ε)`
satisfying `Green36Property A B`) into two exact, lossless components:
1. `H1`: **Automatic Group-Order Lower Bound & `1 / d` Precision Bridge** — proves that
   `Green36Property A B` implies `|A_0| * |B_0| = |A_0 + B_0| ≤ Nat.card H` for any `n ≥ 1`, making
   `n^(2 - ε) ≤ Nat.card H` completely redundant, and lifts discrete exponents `1 / d` (`d ≥ 1`)
   to arbitrary real `ε > 0`.
2. `H2`: **Streamlined Rational-Exponent Double-Product Core** — for every `d ≥ 1` and `N`,
   existence of `n ≥ max N 1`, finite abelian `H` with `|H| ≤ n^(2 + 1/d)`, and `A, B : Fin n → Finset H`
   with `|A_i| * |B_i| ≥ n^(2 - 1/d)` satisfying `Green36Property A B`.
-/

namespace OMA.R_Green36_green_36_R1

open Filter
open scoped Pointwise Classical

/-- Automatic group-order lower bound and `1 / d` precision bridge: dropping the redundant lower
bound `n^(2-ε) ≤ |H|` and discretizing `ε = 1 / d` implies `Green36.green_36`. -/
def H1 : Prop :=
  (∀ d N : ℕ, 1 ≤ d →
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
        (Nat.card H : ℝ) ≤ (n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ)) ∧
        (∀ i : Fin n, (n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ)) ≤ ((A i).card : ℝ) * ((B i).card : ℝ)) ∧
        Green36.Green36Property A B) →
  ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
      (n : ℝ) ^ (2 - ε) ≤ (Nat.card H : ℝ) ∧
      (Nat.card H : ℝ) ≤ (n : ℝ) ^ (2 + ε) ∧
      (∀ i : Fin n, (n : ℝ) ^ (2 - ε) ≤ ((A i).card : ℝ) * ((B i).card : ℝ)) ∧
      Green36.Green36Property A B

/-- Streamlined rational-exponent double-product core: for every `d ≥ 1` and `N`, there exist
`n ≥ max N 1`, a finite abelian group `H` of size `≤ n^(2 + 1/d)`, and `A, B : Fin n → Finset H`
satisfying `|A_i| * |B_i| ≥ n^(2 - 1/d)` and `Green36.Green36Property A B`. -/
def H2 : Prop :=
  ∀ d N : ℕ, 1 ≤ d →
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
        (Nat.card H : ℝ) ≤ (n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ)) ∧
        (∀ i : Fin n, (n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ)) ≤ ((A i).card : ℝ) * ((B i).card : ℝ)) ∧
        Green36.Green36Property A B
end OMA.R_Green36_green_36_R1
end
-- STEP Green36.green_36.R1.H1
example : OMA.R_Green36_green_36_R1.H1 := by
  unfold OMA.R_Green36_green_36_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green36.green_36.R1.H1
-- END Green36.green_36.R1

-- ANC R Green37.green_37_lower_bound.R1
section

-- Reduction Green37.green_37_lower_bound.R1 of Ben Green's Open Problem 37 — green 37 lower bound
-- Credit: @estebanlearns
-- Reduces the asymptotic sequence / Big-O conjecture into three purely finitary, non-redundant statements in ℕ:
--   H1: Pure ℕ polynomial lower bound N^n ≤ m(N, K)^(n + 1) for n ≥ 2 (exponents ≥ 2/3, the open regime)
--   H2: Monotonicity of minimum AP-cover cardinality Green37.m N k in progression length k
--   H3: Exact base-level bounds at k = 1 (positivity) and k = 2 (sharp Rédei-Rényi / Golomb bound 2N ≤ m(N,2)(m(N,2)-1))

/-!
# Reduction Green37.green_37_lower_bound.R1
-/

namespace OMA.R_Green37_green_37_lower_bound_R1

open Filter Finset Real
open scoped Asymptotics

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ K : ℕ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    N ^ n ≤ Green37.m N K ^ (n + 1)

def H2 : Prop :=
  ∀ N k₁ k₂ : ℕ, k₁ ≤ k₂ → Green37.m N k₁ ≤ Green37.m N k₂

def H3 : Prop :=
  (∀ N : ℕ, 1 ≤ N → 1 ≤ Green37.m N 1) ∧
  (∀ N : ℕ, 2 * N ≤ Green37.m N 2 * (Green37.m N 2 - 1))

lemma exists_inv_succ_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  refine ⟨n, ?_⟩
  set D : ℝ := (n : ℝ) + 1
  have hD_pos : 0 < D := by positivity
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  have hnD : 1 / ε < D := by linarith
  have h1 : ε * (1 / ε) < ε * D := mul_lt_mul_of_pos_left hnD hε
  have h2 : ε * (1 / ε) = 1 := by field_simp [hε_ne]
  have hD_inv : 0 < (1 : ℝ) / D := by positivity
  have h3 : 1 * ((1 : ℝ) / D) < (ε * D) * ((1 : ℝ) / D) :=
    mul_lt_mul_of_pos_right (by linarith) hD_inv
  have h4 : (ε * D) * ((1 : ℝ) / D) = ε := by field_simp [hD_ne]
  linarith

lemma inv_le_inv_of_pos_le {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    (1 : ℝ) / B ≤ (1 : ℝ) / A := by
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hA_inv : 0 ≤ (1 : ℝ) / A := by positivity
  have hB_inv : 0 ≤ (1 : ℝ) / B := by positivity
  have h1 : ((1 : ℝ) / A) * A ≤ ((1 : ℝ) / A) * B := mul_le_mul_of_nonneg_left hAB hA_inv
  have h2 : ((1 : ℝ) / A) * A = 1 := by field_simp [hA_ne]
  have h3 : 1 * ((1 : ℝ) / B) ≤ (((1 : ℝ) / A) * B) * ((1 : ℝ) / B) :=
    mul_le_mul_of_nonneg_right (by linarith) hB_inv
  have h4 : (((1 : ℝ) / A) * B) * ((1 : ℝ) / B) = (1 : ℝ) / A := by field_simp [hB_ne]
  linarith

lemma nat_pow_le_pow {a b : ℕ} (hab : a ≤ b) : ∀ m : ℕ, a ^ m ≤ b ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : a ^ (k + 1) = a ^ k * a := by ring
    have h2 : b ^ (k + 1) = b ^ k * b := by ring
    rw [h1, h2]
    exact Nat.mul_le_mul ih hab

lemma pow_lt_pow_succ_of_lt {x y : ℝ} (hy : 0 ≤ y) (hlt : y < x) :
    ∀ n : ℕ, y ^ (n + 1) < x ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.zero_add, pow_one]
    exact hlt
  | succ k ih =>
    have hx_pos : 0 < x := lt_of_le_of_lt hy hlt
    have hyk_nonneg : 0 ≤ y ^ (k + 1) := pow_nonneg hy (k + 1)
    have hstep1 : y ^ (k + 1) * y ≤ y ^ (k + 1) * x :=
      mul_le_mul_of_nonneg_left (le_of_lt hlt) hyk_nonneg
    have hstep2 : y ^ (k + 1) * x < x ^ (k + 1) * x :=
      mul_lt_mul_of_pos_right ih hx_pos
    have hp1 : y ^ (k + 1 + 1) = y ^ (k + 1) * y := by ring
    have hp2 : x ^ (k + 1 + 1) = x ^ (k + 1) * x := by ring
    rw [hp1, hp2]
    exact lt_of_le_of_lt hstep1 hstep2

lemma rpow_le_of_pow_le {N m n : ℕ} (hpow : N ^ n ≤ m ^ (n + 1)) :
    (N : ℝ) ^ (1 - (1 : ℝ) / ((n : ℝ) + 1)) ≤ (m : ℝ) := by
  set x : ℝ := (N : ℝ) ^ (1 - (1 : ℝ) / ((n : ℝ) + 1))
  have hy : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hD_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hD_ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hD_pos
  have hexp : (1 - (1 : ℝ) / ((n : ℝ) + 1)) * (((n + 1 : ℕ) : ℝ)) = (n : ℝ) := by
    push_cast
    field_simp [hD_ne]
    ring
  have hx_pow : x ^ (n + 1) = (N : ℝ) ^ n := by
    dsimp only [x]
    rw [← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul hN, hexp, Real.rpow_natCast]
  have hcast : (N : ℝ) ^ n ≤ (m : ℝ) ^ (n + 1) := by
    exact_mod_cast hpow
  have hxy_pow : x ^ (n + 1) ≤ (m : ℝ) ^ (n + 1) := by
    rw [hx_pow]
    exact hcast
  by_contra hnot
  have hlt : (m : ℝ) < x := not_le.mp hnot
  have hlt_pow : (m : ℝ) ^ (n + 1) < x ^ (n + 1) := pow_lt_pow_succ_of_lt hy hlt n
  linarith

lemma isBigO_of_pow_bound {k n N₀ : ℕ}
    (hbound : ∀ N : ℕ, N₀ ≤ N → N ^ n ≤ Green37.m N k ^ (n + 1)) :
    (fun N : ℕ => (N : ℝ) ^ (1 - (1 : ℝ) / ((n : ℝ) + 1))) =O[atTop]
      fun N => (Green37.m N k : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩⟩
  have hle : (N : ℝ) ^ (1 - (1 : ℝ) / ((n : ℝ) + 1)) ≤ (Green37.m N k : ℝ) :=
    rpow_le_of_pow_le (hbound N hN)
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ (1 - (1 : ℝ) / ((n : ℝ) + 1)) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hm_nonneg : (0 : ℝ) ≤ (Green37.m N k : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hN_nonneg, Real.norm_of_nonneg hm_nonneg, one_mul]
  exact hle
end OMA.R_Green37_green_37_lower_bound_R1
end

-- BEGIN Green37.green_37_lower_bound.R1.H1.R1
section

-- Reduction Green37.green_37_lower_bound.R1.H1.R1 of Step H1 (Green's Open Problem 37)
-- Credit: @estebanlearns
-- Reference: Ben Green & Imre Z. Ruzsa (2019), On the arithmetic Kakeya conjecture of Katz and Tao,
--   Periodica Mathematica Hungarica 78, 135-151 (arXiv:1712.02108).
-- Reduces the unbounded-universe sInf inequality R1.H1 to three pairwise non-redundant statements:
--   H1: Compact-interval, sInf-free, prime-scale Arithmetic Kakeya Core (A ⊆ [0, |A|*p], p prime)
--   H2: Compact-Diameter / Gap-Compression Theorem (optimal AP-covers live in [0, m(N,k)*N])
--   H3: N-scale monotonicity of Green37.m and Bertrand prime-scale bridging (p ∈ [N/2, N])

/-!
# Reduction Green37.green_37_lower_bound.R1.H1.R1
-/

namespace OMA.R_Green37_green_37_lower_bound_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ K : ℕ, 0 < K ∧ ∃ P₀ : ℕ,
    ∀ p : ℕ, Nat.Prime p → P₀ ≤ p →
      ∀ A : Finset ℕ, (∀ x ∈ A, x ≤ A.card * p) →
        Green37.IsAPCover (A : Set ℕ) p K →
          p ^ n ≤ A.card ^ (n + 1)

def H2 : Prop :=
  ∀ N k : ℕ, 1 ≤ N → 1 ≤ k →
    ∃ A : Finset ℕ, A.card = Green37.m N k ∧
      Green37.IsAPCover (A : Set ℕ) N k ∧
      ∀ x ∈ A, x ≤ Green37.m N k * N

def H3 : Prop :=
  (∀ N₁ N₂ k : ℕ, N₁ ≤ N₂ → Green37.m N₁ k ≤ Green37.m N₂ k) ∧
  (∀ N : ℕ, 2 ≤ N → ∃ p : ℕ, Nat.Prime p ∧ N ≤ 2 * p ∧ p ≤ N)

lemma nat_pow_le_pow {a b : ℕ} (hab : a ≤ b) : ∀ m : ℕ, a ^ m ≤ b ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul ih hab

lemma nat_two_pow_pos : ∀ m : ℕ, 0 < 2 ^ m := by
  intro m
  induction m with
  | zero => omega
  | succ k ih =>
    rw [pow_succ]
    omega

lemma nat_le_of_pow_succ_le {a b m : ℕ} (h : a ^ (m + 1) ≤ b ^ (m + 1)) : a ≤ b := by
  by_contra hnot
  have hlt : b < a := by omega
  have hpow_lt : ∀ r : ℕ, b ^ (r + 1) < a ^ (r + 1) := by
    intro r
    induction r with
    | zero => simpa using hlt
    | succ r ih =>
      have ha_pos : 0 < a := by omega
      have h1 : b ^ (r + 1) * b ≤ b ^ (r + 1) * a := Nat.mul_le_mul_left _ (by omega)
      have h2 : b ^ (r + 1) * a < a ^ (r + 1) * a := Nat.mul_lt_mul_of_pos_right ih ha_pos
      rw [pow_succ b (r + 1), pow_succ a (r + 1)]
      exact lt_of_le_of_lt h1 h2
  have hc := hpow_lt m
  omega
end OMA.R_Green37_green_37_lower_bound_R1_H1_R1
end
-- STEP Green37.green_37_lower_bound.R1.H1.R1.H2
example : OMA.R_Green37_green_37_lower_bound_R1_H1_R1.H2 := by
  unfold OMA.R_Green37_green_37_lower_bound_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green37.green_37_lower_bound.R1.H1.R1.H2
-- STEP Green37.green_37_lower_bound.R1.H1.R1.H3
example : OMA.R_Green37_green_37_lower_bound_R1_H1_R1.H3 := by
  unfold OMA.R_Green37_green_37_lower_bound_R1_H1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green37.green_37_lower_bound.R1.H1.R1.H3
-- END Green37.green_37_lower_bound.R1.H1.R1

-- BEGIN Green4.large_green_4.R1
section

/-! Keevash, Lifshitz and Minzer, On the largest product-free subsets of
the alternating groups. Isolate the lower bound for the model family,
their approximate containment theorem, and the subsequent upgrade to
exact containment. Finiteness then turns containment into equality. -/
open Filter Green4 Set
open scoped Topology
namespace OMA.R_Green4_large_green_4_R1

/-- The model construction reaches the density threshold for approximate stability. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, ∃ (x : Fin n) (I : Set (Fin n)),
  (n:ℝ)^(-(33:ℝ)/50) ≤
    ((extremalFamily x I).ncard:ℝ) / Fintype.card (alternatingGroup (Fin n))

/-- Approximate containment up to inversion at the density threshold of Theorem 1.2. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, ∀ S : Set (alternatingGroup (Fin n)),
  ProdFree S → (n:ℝ)^(-(33:ℝ)/50) ≤ (S.ncard:ℝ) / Fintype.card (alternatingGroup (Fin n)) →
  ∃ (x : Fin n) (I : Set (Fin n)),
    ((S \ extremalFamily x I).ncard:ℝ) / Fintype.card (alternatingGroup (Fin n)) < (n:ℝ)^(-(33:ℝ)/50) ∨
    ((S \ (extremalFamily x I).image (·⁻¹)).ncard:ℝ) / Fintype.card (alternatingGroup (Fin n)) <
      (n:ℝ)^(-(33:ℝ)/50)

/-- Upgrade approximate containment at the size of the largest model family.
The witness of exact containment may be a different model family. -/
def H3 : Prop := ∀ᶠ n : ℕ in atTop, ∀ S : Set (alternatingGroup (Fin n)),
  ProdFree S → (∀ (x : Fin n) (I : Set (Fin n)), (extremalFamily x I).ncard ≤ S.ncard) →
  (∃ (x : Fin n) (I : Set (Fin n)),
    ((S \ extremalFamily x I).ncard:ℝ) / Fintype.card (alternatingGroup (Fin n)) < (n:ℝ)^(-(33:ℝ)/50) ∨
    ((S \ (extremalFamily x I).image (·⁻¹)).ncard:ℝ) / Fintype.card (alternatingGroup (Fin n)) <
      (n:ℝ)^(-(33:ℝ)/50)) →
  ∃ (x : Fin n) (I : Set (Fin n)), S ⊆ extremalFamily x I ∨ S ⊆ (extremalFamily x I).image (·⁻¹)

theorem model_product_free {n : ℕ} (x : Fin n) (I : Set (Fin n)) :
    ProdFree (extremalFamily x I) := by
  intro a ha b hb hab
  have him : a.val (b.val x) ∈ I.image a.val := ⟨b.val x,hb.1,rfl⟩
  exact Set.disjoint_left.mp ha.2 him hab.1

theorem inverse_product_free {G : Type*} [Group G] {S : Set G} (h : ProdFree S) :
    ProdFree (S.image (·⁻¹)) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ⟨c,hc,he⟩
  apply h b hb a ha
  have hc' : c = b*a := by
    simpa using congrArg (fun d : G ↦ d⁻¹) he
  simpa only [hc'] using hc
end OMA.R_Green4_large_green_4_R1
end
-- STEP Green4.large_green_4.R1.H1
example : OMA.R_Green4_large_green_4_R1.H1 := by
  unfold OMA.R_Green4_large_green_4_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green4.large_green_4.R1.H1
-- STEP Green4.large_green_4.R1.H3
example : OMA.R_Green4_large_green_4_R1.H3 := by
  unfold OMA.R_Green4_large_green_4_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green4.large_green_4.R1.H3
-- END Green4.large_green_4.R1

-- BEGIN Green4.large_green_4.R2
section

-- Reduction Green4.large_green_4.R2 of Ben Green's Open Problem 4 — large green 4
-- Credit: @max-otc
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Keevash, Lifshitz and Minzer, On the largest product-free subsets of the alternating groups,
arXiv:2205.15191, Theorem 1.1.

* H1: every model family `{π | π x ∈ I, π(I) ∩ I = ∅}` is product-free. For `a, b` in the family,
  `b x ∈ I` and `a(I) ∩ I = ∅` give `(a b) x ∉ I`.
* H2: for large `n`, every product-free subset of `A_n` of maximum size lies inside a model family
  or inside the image of one under inversion (the stability and exactness part of Theorem 1.1).
* `main`: inversion keeps product-freeness, so the model family that contains `S` is product-free
  and at most as large as `S`; a finite set contained in a set of at most its size is that set.
-/

namespace OMA.R_Green4_large_green_4_R2

open Filter Green4

/-- The model families are product-free. -/
def H1 : Prop :=
  ∀ (n : ℕ) (x : Fin n) (I : Set (Fin n)), ProdFree (extremalFamily x I)

/-- Keevash-Lifshitz-Minzer: a product-free subset of `A_n` of maximum size lies in a model
family or in its image under inversion. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ S : Set (alternatingGroup (Fin n)),
    MaximalFor (ProdFree (M := alternatingGroup (Fin n))) Set.ncard S →
    ∃ (x : Fin n) (I : Set (Fin n)),
      S ⊆ extremalFamily x I ∨ S ⊆ (extremalFamily x I).image (·⁻¹)

lemma prodFree_image_inv {G : Type*} [Group G] {S : Set G} (h : ProdFree S) :
    ProdFree (S.image (·⁻¹)) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ⟨c, hc, hcab⟩
  have hc' : c = b * a := by simpa using congrArg (·⁻¹) hcab
  exact h b hb a ha (hc' ▸ hc)
end OMA.R_Green4_large_green_4_R2
end
-- STEP Green4.large_green_4.R2.H1
example : OMA.R_Green4_large_green_4_R2.H1 := by
  unfold OMA.R_Green4_large_green_4_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green4.large_green_4.R2.H1
-- END Green4.large_green_4.R2

-- BEGIN Green40.green_40.upper_bound_f_two.R1
section

-- Credit: @steveDOTdigital
namespace OMA.R_Green40_green_40_upper_bound_f_two_R1

open Green40 Filter
open scoped ENNReal

-- Davydov, Marcugini and Pambianco, arXiv:2511.02542, radius two and r ≥ 28.
-- Shorter codes can be padded by unrestricted coordinates, preserving codimension.
def H1 : Prop :=
  ∀ k : ℕ, 10 ≤ k →
    let n := 26 * 2 ^ k - 1
    ∃ V : Submodule (ZMod 2) (𝔽₂ n), IsCoveringSubspace n 2 V ∧
      Nat.card V = 2 ^ (n - 2 * (k + 4))

-- Independent numerical step: use the radius-two ball size 1 + n + n.choose 2.
-- Along these lengths the density tends to 676 / 512, below the required bound.
def H2 : Prop :=
  ∀ b : ℕ, ∃ k : ℕ, 10 ≤ k ∧
    let n := 26 * 2 ^ k - 1
    b ≤ n ∧
      ((2 ^ (n - 2 * (k + 4)) : ℕ) : ℝ≥0∞) * (Nat.card (hammingBall n 2) : ℝ≥0∞) /
        (2 ^ n : ℝ≥0∞) ≤ 1.4238
end OMA.R_Green40_green_40_upper_bound_f_two_R1
end
-- STEP Green40.green_40.upper_bound_f_two.R1.H1
example : OMA.R_Green40_green_40_upper_bound_f_two_R1.H1 := by
  unfold OMA.R_Green40_green_40_upper_bound_f_two_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green40.green_40.upper_bound_f_two.R1.H1
-- STEP Green40.green_40.upper_bound_f_two.R1.H2
example : OMA.R_Green40_green_40_upper_bound_f_two_R1.H2 := by
  unfold OMA.R_Green40_green_40_upper_bound_f_two_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green40.green_40.upper_bound_f_two.R1.H2
-- END Green40.green_40.upper_bound_f_two.R1

-- BEGIN Green40.green_40.variants.arbitrary_subsets.R1
section

/-! Reduction to divergence along even radii and a one-step density bound. -/

namespace OMA.R_Green40_green_40_variants_arbitrary_subsets_R1

open Filter Topology
open scoped ENNReal

def H1 : Prop :=
  Tendsto (fun j : ℕ => Green40.f_tilde (2 * j)) atTop (𝓝 ⊤)

def H2 : Prop :=
  ∀ r : ℕ, 0 < r → Green40.f_tilde (r + 1) ≤ 6 * Green40.f_tilde r
end OMA.R_Green40_green_40_variants_arbitrary_subsets_R1
end
-- STEP Green40.green_40.variants.arbitrary_subsets.R1.H2
example : OMA.R_Green40_green_40_variants_arbitrary_subsets_R1.H2 := by
  unfold OMA.R_Green40_green_40_variants_arbitrary_subsets_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green40.green_40.variants.arbitrary_subsets.R1.H2
-- END Green40.green_40.variants.arbitrary_subsets.R1

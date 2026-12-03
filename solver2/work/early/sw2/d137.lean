import Mathlib
import FormalConjectures.Paper.IrvingLeatherStableMatchings
import FormalConjectures.Paper.KaplanskyUInvariant
import FormalConjectures.Wikipedia.InscribedSquare
import FormalConjectures.Wikipedia.InvariantSubspaceProblem
import FormalConjectures.Wikipedia.JacobianConjecture
import FormalConjectures.Wikipedia.Jacobson
import FormalConjectures.Wikipedia.JugglerConjecture
import FormalConjectures.Wikipedia.Kakeya
import FormalConjectures.Wikipedia.Kaplansky
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Logic.Denumerable
import Mathlib.Topology.MetricSpace.HausdorffDimension
set_option maxHeartbeats 40000

-- BEGIN InscribedSquare.exists_inscribed_rectangle_of_smooth.R1
section

/-!
# The smooth rectangular peg problem

Use the Greene–Lobb rotated-chord intersection and the unit rotation
corresponding to the prescribed side ratio. The algebraic conversion
checks the exact diagonal and side conditions of the upstream rectangle.

Source: Greene and Lobb, arXiv:2005.09193.
Credit: @justusklocke-cloud
-/

namespace OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1

open Topology ContDiff Manifold InscribedSquare
open scoped EuclideanGeometry

theorem rectangle_from_rotated_diagonals (e : ℝ² ≃ₗᵢ[ℝ] ℂ) {a b c d : ℝ²} {ζ : ℂ} {r : ℝ}
    (hNorm : ‖ζ‖ = 1) (hMinus : 1 - ζ ≠ 0) (hPlus : 1 + ζ ≠ 0)
    (hRatio : ‖1 - ζ‖ = r * ‖1 + ζ‖)
    (hMid : e a + e c = e b + e d) (hRot : e b - e d = ζ * (e a - e c))
    (hDiag : e a - e c ≠ 0) : IsRectangle a b c d r := by
  have hAB : e a - e b = ((1 - ζ) * (e a - e c)) / 2 := by
    apply (eq_div_iff (show (2 : ℂ) ≠ 0 by norm_num)).mpr
    calc
      _ = (e a - e c) - (e b - e d) := by linear_combination hMid
      _ = _ := by rw [hRot]; ring
  have hBC : e b - e c = ((1 + ζ) * (e a - e c)) / 2 := by
    apply (eq_div_iff (show (2 : ℂ) ≠ 0 by norm_num)).mpr
    calc
      _ = (e a - e c) + (e b - e d) := by linear_combination -hMid
      _ = _ := by rw [hRot]; ring
  have hnAB : e a - e b ≠ 0 := by
    rw [hAB]
    exact div_ne_zero (mul_ne_zero hMinus hDiag) (by norm_num)
  have hnBC : e b - e c ≠ 0 := by
    rw [hBC]
    exact div_ne_zero (mul_ne_zero hPlus hDiag) (by norm_num)
  have hab : a ≠ b := fun h => hnAB (by rw [h,sub_self])
  have hbc : b ≠ c := fun h => hnBC (by rw [h,sub_self])
  have hd (p q : ℝ²) : dist p q = ‖e p - e q‖ := by
    rw [← e.isometry.dist_eq p q,dist_eq_norm]
  refine ⟨e.injective (by simpa only [map_add] using hMid),?_,hab,hbc,?_⟩
  · rw [hd a c, hd b d, hRot, norm_mul, hNorm, one_mul]
  · apply (div_eq_iff (dist_ne_zero.mpr hbc)).mpr
    have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hd a b, hd b c, hAB, hBC, norm_div, norm_div, norm_mul, norm_mul, hTwo,hRatio]
    ring

/-- The Greene–Lobb intersection away from the diagonal of the chord tori. -/
def H1 : Prop :=
  ∀ (γ : Circle → ℝ²), IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ →
    ∀ ζ : ℂ, ‖ζ‖ = 1 → 1 - ζ ≠ 0 → 1 + ζ ≠ 0 →
      let e := Complex.orthonormalBasisOneI.repr.symm
      ∃ a b c d : Circle, e (γ a) + e (γ c) = e (γ b) + e (γ d) ∧
        e (γ b) - e (γ d) = ζ * (e (γ a) - e (γ c)) ∧
        e (γ a) - e (γ c) ≠ 0

/-- Prescribe the side ratio by a unit rotation. -/
def H2 : Prop :=
  ∀ r : ℝ, 0 < r → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ 1 - ζ ≠ 0 ∧ 1 + ζ ≠ 0 ∧
    ‖1 - ζ‖ = r * ‖1 + ζ‖
end OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1
end
-- STEP InscribedSquare.exists_inscribed_rectangle_of_smooth.R1.H2
example : OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1.H2 := by
  unfold OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP InscribedSquare.exists_inscribed_rectangle_of_smooth.R1.H2
-- END InscribedSquare.exists_inscribed_rectangle_of_smooth.R1

-- BEGIN InvariantSubspaceProblem.Invariant_subspace_problem.R1
section

/-!
An infinite-dimensional separable complex Hilbert space is isometric to
the square-summable complex sequences. On that space a noninjective
scalar shift gives an eigenline, and a shift with nondense range gives
a nontrivial closed invariant subspace.
-/

namespace OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1

open scoped lp

def H1 : Prop :=
  ∀ (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (z : ℂ),
    (¬ Function.Injective (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) ∨
      ¬ DenseRange (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ))) →
    Nonempty (InvariantSubspaceProblem.ClosedInvariantSubspace T)

def H2 : Prop :=
  ∀ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ),
    (∀ z : ℂ, Function.Injective (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) ∧
      DenseRange (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ))) →
    Nonempty (InvariantSubspaceProblem.ClosedInvariantSubspace T)

section Proof

open Function InvariantSubspaceProblem

private theorem sequence_model (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] [CompleteSpace H]
    (hfinite : ¬ FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)) := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  let B (i : w) : Set H := Metric.ball (b i) (1 / 2)
  have hSep : Pairwise (Disjoint on B) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi := Metric.mem_ball.mp hxi
    have hj := Metric.mem_ball.mp hxj
    have hdist := dist_triangle_left (b i) (b j) x
    have hs : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ) (b i) (b j), b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one,
        b.orthonormal.inner_eq_zero hij]
      norm_num
    nlinarith [dist_nonneg (x := b i) (y := b j)]
  let _ : Countable w := hSep.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  have hInf : ¬ Finite w := by
    intro h
    let _ := Fintype.ofFinite w
    exact hfinite b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  let _ : Infinite w := not_finite_iff_infinite.mp hInf
  let _ : Denumerable w := Classical.choice (nonempty_denumerable w)
  let e := Denumerable.eqv w
  let v (i : ℕ) := b (e.symm i)
  have hv : Orthonormal ℂ v := b.orthonormal.comp e.symm e.symm.injective
  have hrange : Set.range v = Set.range b := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, by simp [v]⟩
  have hspan : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [hrange, b.dense_span]
  exact ⟨(HilbertBasis.mk hv hspan).repr⟩

private theorem pullback_solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : H ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)) (T : H →L[ℂ] H)
    (V : ClosedInvariantSubspace
      (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap))) :
    Nonempty (ClosedInvariantSubspace T) := by
  let S := V.toSubspace.comap e.toLinearEquiv.toLinearMap
  have hSbot : S ≠ ⊥ := by
    intro hs
    apply V.ne_bot
    apply Submodule.comap_injective_of_surjective e.surjective
    simpa only [S, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr e.injective] using hs
  have hStop : S ≠ ⊤ := by
    intro hs
    apply V.ne_top
    apply Submodule.comap_injective_of_surjective e.surjective
    simpa only [S, Submodule.comap_top] using hs
  refine ⟨⟨S, hSbot, hStop, V.is_closed.preimage e.continuous, ?_⟩⟩
  rw [Submodule.map_le_iff_le_comap]
  intro x hx
  change e (T x) ∈ V.toSubspace
  have hx' : e x ∈ V.toSubspace := hx
  have hm := V.is_fixed (Submodule.mem_map_of_mem hx')
  simpa using hm
end Proof
end OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1
end
-- STEP InvariantSubspaceProblem.Invariant_subspace_problem.R1.H1
example : OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1.H1 := by
  unfold OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP InvariantSubspaceProblem.Invariant_subspace_problem.R1.H1
-- END InvariantSubspaceProblem.Invariant_subspace_problem.R1

-- BEGIN IrvingLeather.irving_leather_pow_two.R1
section

/-! Reduction of the Irving-Leather conjecture at powers of two.

Proved here, inside `main`: the cases k = 0 and k = 1, and the lower bound at k = 2
(an explicit profile of size 4 with ten stable matchings).

Left as hypotheses:
* H1, a known result: the Irving-Leather lower bound (used here only for k ≥ 3). Source: Irving and Leather,
  The complexity of counting stable marriages, SIAM J. Comput. 15 (1986); see also Thurber,
  Concerning the maximum number of stable matchings in the stable marriage problem,
  Discrete Math. 248 (2002), Section 2, and Thomas, A recurrence giving a lower bound for
  stable matchings (OEIS A005154), Proposition 1.
* H2, a known result: M(4) ≤ 10. Source: the exhaustive computer search of Eilers (1999),
  as reported by Thurber (2002).
* H3, open: the upper bound for k ≥ 3. The value M(8) is not known. -/

open StableMarriage IrvingLeather

namespace OMA.R_IrvingLeather_irving_leather_pow_two_R1

/-- Known (Irving and Leather 1986; Thurber 2002, Section 2). The Irving-Leather construction:
at size 2^k some profile has at least a_k stable matchings. This is the same statement as H2
of the reduction R1 of the growth-rate problem, so one proof serves both. -/
def H1 : Prop :=
  ∀ k : ℕ, irvingLeatherCount k ≤ maxStableMatchings (2 ^ k)

/-- Known (Eilers 1999, exhaustive computer search; reported in Thurber 2002). No profile of
size 4 has more than 10 stable matchings. -/
def H2 : Prop :=
  ∀ p : StableMarriage.Profile 4, StableMarriage.numStableMatchings p ≤ 10

/-- Open. Upper bound for sizes 8 and above: no profile of size 2^k has more than a_k stable
matchings. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ p : StableMarriage.Profile (2 ^ k),
    StableMarriage.numStableMatchings p ≤ IrvingLeather.irvingLeatherCount k

/-- A family of distinct stable matchings bounds the count from below. -/
theorem le_num {n N : ℕ} (p : Profile n) (F : Fin N → Matching n)
    (hF : ∀ i, IsStable p (F i)) (hinj : Function.Injective F) :
    N ≤ numStableMatchings p := by
  classical
  unfold numStableMatchings
  have h := Fintype.card_le_of_injective
    (fun i : Fin N => (⟨F i, hF i⟩ : {μ : Matching n // IsStable p μ}))
    (fun i j hij => hinj (congrArg Subtype.val hij))
  rw [Fintype.card_fin] at h
  convert h

/-- There are at most n! stable matchings. -/
theorem num_le_factorial {n : ℕ} (p : Profile n) :
    numStableMatchings p ≤ n.factorial := by
  classical
  unfold numStableMatchings
  calc Fintype.card {μ : Matching n // IsStable p μ}
      ≤ Fintype.card (Matching n) := Fintype.card_subtype_le _
    _ = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

theorem lower_one : ∃ p : Profile 1, 1 ≤ numStableMatchings p := by
  refine ⟨default, le_num default (fun _ : Fin 1 => 1) ?_ ?_⟩
  · intro i m w h
    exact h.1 (Subsingleton.elim _ _)
  · intro i j _
    exact Subsingleton.elim _ _

theorem lower_two : ∃ p : Profile 2, 2 ≤ numStableMatchings p := by
  refine ⟨⟨![1, Equiv.swap 0 1], ![Equiv.swap 0 1, 1]⟩,
    le_num _ ![1, Equiv.swap 0 1] ?_ ?_⟩
  · intro i m w
    unfold IsBlockingPair
    revert i m w
    decide
  · decide

/-- The profile with `manRank m w = m xor w` and `womanRank w m = 3 - (m xor w)` has ten
stable matchings. -/
theorem lower_four : ∃ p : Profile 4, 10 ≤ numStableMatchings p := by
  refine ⟨⟨![1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
        Equiv.swap 0 3 * Equiv.swap 1 2],
      ![Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 3,
        Equiv.swap 0 1 * Equiv.swap 2 3, 1]⟩,
    le_num _ ![1, Equiv.swap 2 3, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3,
      Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2,
      Equiv.swap 3 2 * Equiv.swap 1 3 * Equiv.swap 0 1,
      Equiv.swap 0 2 * Equiv.swap 1 3,
      Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3,
      Equiv.swap 1 3 * Equiv.swap 2 1 * Equiv.swap 0 2,
      Equiv.swap 0 3 * Equiv.swap 1 2] ?_ ?_⟩
  · intro i m w
    unfold IsBlockingPair
    revert i m w
    decide
  · decide

theorem le_max {n : ℕ} (p : Profile n) :
    numStableMatchings p ≤ maxStableMatchings n :=
  Finset.le_sup (f := fun p : Profile n => numStableMatchings p) (Finset.mem_univ p)
end OMA.R_IrvingLeather_irving_leather_pow_two_R1
end
-- STEP IrvingLeather.irving_leather_pow_two.R1.H1
example : OMA.R_IrvingLeather_irving_leather_pow_two_R1.H1 := by
  unfold OMA.R_IrvingLeather_irving_leather_pow_two_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP IrvingLeather.irving_leather_pow_two.R1.H1
-- STEP IrvingLeather.irving_leather_pow_two.R1.H2
example : OMA.R_IrvingLeather_irving_leather_pow_two_R1.H2 := by
  unfold OMA.R_IrvingLeather_irving_leather_pow_two_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP IrvingLeather.irving_leather_pow_two.R1.H2
-- END IrvingLeather.irving_leather_pow_two.R1

-- BEGIN JacobianConjecture.jacobian_conjecture_two_variables.R1
section

/-!
# Jacobian conjecture, two variables

The target asks that every regular function in two variables over a field of characteristic zero
with invertible Jacobian determinant has a regular inverse. The pinned module proves the bridge
`sanity_check_condition_1`: an invertible Jacobian determinant is exactly a nonzero constant
determinant. This reduction separates that proved reformulation of the hypothesis from the
genuinely open invertibility core.
-/

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1

open MvPolynomial RegularFunction

-- Reduction JacobianConjecture.jacobian_conjecture_two_variables.R1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-- Open core: a two-variable regular function over a characteristic-zero field whose Jacobian
    determinant is a nonzero constant has a regular inverse. -/
def H1 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2)),
    (∃ c : k, c ≠ 0 ∧ F.Jacobian.det = .C c) →
      ∃ (G : RegularFunction k (Fin 2) (Fin 2)),
        G.comp F = id k (Fin 2) ∧ F.comp G = id k (Fin 2)

/-- Proved bridge (`sanity_check_condition_1`, JacobianConjecture.lean:134): an invertible
    Jacobian determinant is exactly a nonzero constant determinant. -/
def H2 : Prop :=
  ∀ {k σ : Type} [Fintype σ] [DecidableEq σ] [Field k] (F : RegularFunction k σ σ),
    IsUnit F.Jacobian.det ↔ (∃ c : k, c ≠ 0 ∧ F.Jacobian.det = .C c)
end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1
end
-- STEP JacobianConjecture.jacobian_conjecture_two_variables.R1.H2
example : OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1.H2 := by
  unfold OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP JacobianConjecture.jacobian_conjecture_two_variables.R1.H2
-- END JacobianConjecture.jacobian_conjecture_two_variables.R1

-- BEGIN Jacobson.jacobson_conjecture.R1
section

-- Reduction Jacobson.jacobson_conjecture.R1 of Jacobson's conjecture for Noetherian rings.
-- Credit: @marcusbuffett

/-!
# Jacobson's conjecture: the classical cases, and the open rest

The conjecture: in a left and right Noetherian ring `R`, `⋂ₙ J(R)ⁿ = 0`.

* `H1` (classical): the conjecture holds when `R` is commutative (Krull's intersection
  theorem, 1938) or semiprimary (its Jacobson radical is nilpotent and `R / J(R)` is
  semisimple; this includes every left Artinian ring, by Hopkins–Levitzki).
* `H2` (open): the conjecture for left and right Noetherian rings that are neither
  commutative nor semiprimary.

`main` is a case split. This isolates the textbook cases; it is not progress on the
noncommutative conjecture, which `H2` keeps in full.
-/

namespace OMA.R_Jacobson_jacobson_conjecture_R1

/-- Krull and semiprimary cases: commutative or semiprimary Noetherian rings satisfy
Jacobson's conjecture. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsRightNoetherianRing R],
    ((∀ x y : R, x * y = y * x) ∨ IsSemiprimaryRing R) → Jacobson.JacobsonConjectureFor R

/-- The open part: noncommutative, non-semiprimary left and right Noetherian rings. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsRightNoetherianRing R],
    ¬ (∀ x y : R, x * y = y * x) → ¬ IsSemiprimaryRing R → Jacobson.JacobsonConjectureFor R
end OMA.R_Jacobson_jacobson_conjecture_R1
end
-- STEP Jacobson.jacobson_conjecture.R1.H1
example : OMA.R_Jacobson_jacobson_conjecture_R1.H1 := by
  unfold OMA.R_Jacobson_jacobson_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Jacobson.jacobson_conjecture.R1.H1
-- END Jacobson.jacobson_conjecture.R1

-- BEGIN JugglerConjecture.juggler_conjecture.R1
section

-- Reduction JugglerConjecture.juggler_conjecture.R1 of the juggler conjecture
-- Credit: @marcusbuffett

/-!
# The juggler conjecture: a kernel-checked initial range, and the open rest

The juggler step sends an even `n` to `⌊n ^ (1/2)⌋` and an odd `n` to `⌊n ^ (3/2)⌋`; the
conjecture says that every positive integer reaches `1`.

* `H1`: every `n` with `0 < n ≤ 1000` reaches `1`. The step is rewritten with integer square
  roots, and the trajectories are certified term by term inside the Lean kernel.
* `H2`: every `n > 1000` reaches `1`. This is the open conjecture (verified numerically much
  further; the range here is only what fits comfortably in a proof file).
-/

namespace OMA.R_JugglerConjecture_juggler_conjecture_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 0 → n ≤ 1000 → ∃ m, JugglerConjecture.jugglerStep^[m] n = 1

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ∃ m, JugglerConjecture.jugglerStep^[m] n = 1
end OMA.R_JugglerConjecture_juggler_conjecture_R1
end
-- STEP JugglerConjecture.juggler_conjecture.R1.H1
example : OMA.R_JugglerConjecture_juggler_conjecture_R1.H1 := by
  unfold OMA.R_JugglerConjecture_juggler_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP JugglerConjecture.juggler_conjecture.R1.H1
-- END JugglerConjecture.juggler_conjecture.R1

-- BEGIN Kakeya.kakeya_3d.R1
section

/-!
Reduction `Kakeya.kakeya_3d.R1` of the three-dimensional Kakeya set conjecture
(Wang and Zahl [WaZa25], arXiv:2502.17655).
Credit: @B221393

- `H1`: Direction-pigeonholing onto a bounded base ball: for every Kakeya set `S` in `R^3`,
  countable subadditivity of 2-dimensional Hausdorff measure on the unit sphere `S^2` yields
  a radius `R : N` for which the unit directions admitting a segment in `S` based in
  `closedBall 0 R` have positive `2`-dimensional Hausdorff measure.
- `H2`: Wang-Zahl [WaZa25] main lower bound for bounded-base Kakeya sets: any set in `R^3`
  containing unit segments based in `closedBall 0 R` for a positive-`muH[2]`-measure set of
  directions has Hausdorff dimension at least `3`.
- `main`: Proves the ambient upper bound `dimH S <= 3` unconditionally via `dimH_mono` and
  `dimH_univ_eq_finrank`, and combines `H1` and `H2` via `le_antisymm` to conclude `dimH S = 3`.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1

open MeasureTheory Metric

/-- Direction-pigeonholing onto a bounded base ball: every Kakeya set in `R^3` admits a radius
`R` such that the set of unit directions whose segments lie in `S` with basepoint in
`closedBall 0 R` has strictly positive 2-dimensional Hausdorff measure. -/
def H1 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 3)), Kakeya.IsKakeya S →
    ∃ R : ℕ, 0 < MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
      {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1 ∧
        ∃ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
          affineSegment ℝ a (a + v) ⊆ S}

/-- Wang-Zahl [WaZa25] lower bound for bounded-base positive-direction-measure Kakeya sets:
if a set `S` in `R^3` contains unit segments based in `closedBall 0 R` across a set of unit
directions of positive 2-dimensional Hausdorff measure, then `3 <= dimH S`. -/
def H2 : Prop :=
  ∀ (R : ℕ) (S : Set (EuclideanSpace ℝ (Fin 3))),
    0 < MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
      {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1 ∧
        ∃ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
          affineSegment ℝ a (a + v) ⊆ S} →
    (3 : ENNReal) ≤ dimH S
end OMA.R_Kakeya_kakeya_3d_R1
end
-- STEP Kakeya.kakeya_3d.R1.H1
example : OMA.R_Kakeya_kakeya_3d_R1.H1 := by
  unfold OMA.R_Kakeya_kakeya_3d_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Kakeya.kakeya_3d.R1.H1
-- END Kakeya.kakeya_3d.R1

-- BEGIN Kakeya.kakeya_set_conjecture.R1
section
-- Cover argument adapted from OpenAI/math 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0).
open MeasureTheory AffineMap Metric
open scoped ENNReal
namespace OMA.R_Kakeya_kakeya_set_conjecture_R1

def H1 : Prop := ∀ {n : ℕ} {s : ℝ}, 0 < s → ∀ {F : Set (EuclideanSpace ℝ (Fin n))},
    Measure.hausdorffMeasure s F = 0 → ∀ {ε : ℝ≥0∞}, 0 < ε →
    ∃ (x : ℕ → (EuclideanSpace ℝ (Fin n))) (r : ℕ → ℝ) (Z : Set (EuclideanSpace ℝ (Fin n))),
      Z.Countable ∧ F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j) ∧
      (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧
      (∑' j, ENNReal.ofReal (r j) ^ s) ≤ (2 : ℝ≥0∞) ^ s * ε

def H2 : Prop := ∀ {n : ℕ}, 2 ≤ n → ∀ (F : Set (EuclideanSpace ℝ (Fin n))), Kakeya.IsKakeya F → ∀ s : ℝ, 0 < s → s < n → ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ (x : ℕ → (EuclideanSpace ℝ (Fin n))) (r : ℕ → ℝ) (Z : Set (EuclideanSpace ℝ (Fin n))), Z.Countable →
        F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j) → (∀ j, 0 ≤ r j ∧ r j ≤ 1) →
        c ≤ ∑' j, ENNReal.ofReal (r j) ^ s

lemma dim_one (S : Set (EuclideanSpace ℝ (Fin 1)))
    (h : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = 1 → ∃ a, affineSegment ℝ a (a+v) ⊆ S) : dimH S = 1 := by
  let v : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 0 (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  obtain ⟨a, ha⟩ := h v hv
  have hv0 : v ≠ 0 := by intro e; simp [e] at hv
  have hne : a ≠ a + v := by simpa using hv0
  rw [affineSegment_eq_segment] at ha
  apply le_antisymm
  · have hle := dimH_mono (Set.subset_univ S)
    simpa [Real.dimH_univ_eq_finrank] using hle
  · simpa [Real.dimH_segment hne] using dimH_mono ha
end OMA.R_Kakeya_kakeya_set_conjecture_R1
end
-- STEP Kakeya.kakeya_set_conjecture.R1.H1
example : OMA.R_Kakeya_kakeya_set_conjecture_R1.H1 := by
  unfold OMA.R_Kakeya_kakeya_set_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Kakeya.kakeya_set_conjecture.R1.H1
-- END Kakeya.kakeya_set_conjecture.R1

-- BEGIN Kakeya.kakeya_set_conjecture.R2
section

open MeasureTheory AffineMap Metric
open scoped ENNReal

namespace OMA.R_Kakeya_kakeya_set_conjecture_R2

def H1 : Prop := ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))),
    dimH {x : EuclideanSpace ℝ (Fin (n + 1)) | WithLp.toLp 2 (fun i : Fin n => x i.castSucc) ∈ K}
      ≤ dimH K + 1

def H2 : Prop := ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ S : Set (EuclideanSpace ℝ (Fin n)), Kakeya.IsKakeya S → (n : ℝ≥0∞) ≤ dimH S

lemma norm_drop_le {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖(WithLp.toLp 2 (fun i : Fin n => w i.castSucc) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_castSucc]
  exact le_add_of_nonneg_right (by positivity)

lemma exists_unit_dir {n : ℕ} (hn : 0 < n) (u : EuclideanSpace ℝ (Fin n)) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ u = ‖u‖ • v := by
  by_cases hu : u = 0
  · refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp, ?_⟩
    simp [hu]
  · have hpos : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos]
    · rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]

lemma isKakeya_cylinder {n : ℕ} (hn : 0 < n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Kakeya.IsKakeya K) :
    Kakeya.IsKakeya
      {x : EuclideanSpace ℝ (Fin (n + 1)) | WithLp.toLp 2 (fun i : Fin n => x i.castSucc) ∈ K} := by
  intro w hw
  obtain ⟨v, hv, huv⟩ := exists_unit_dir hn
    (WithLp.toLp 2 (fun i : Fin n => w i.castSucc) : EuclideanSpace ℝ (Fin n))
  have hle : ‖(WithLp.toLp 2 (fun i : Fin n => w i.castSucc) : EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
    hw ▸ norm_drop_le w
  obtain ⟨a, ha⟩ := hK v hv
  refine ⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin n => a i) (0 : ℝ)), ?_⟩
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have key : (WithLp.toLp 2 (fun i : Fin n =>
      (lineMap (WithLp.toLp 2 (Fin.snoc (fun i : Fin n => a i) (0 : ℝ)) :
          EuclideanSpace ℝ (Fin (n + 1)))
        (WithLp.toLp 2 (Fin.snoc (fun i : Fin n => a i) (0 : ℝ)) + w) t) i.castSucc) :
        EuclideanSpace ℝ (Fin n))
      = lineMap a (a + v)
          (t * ‖(WithLp.toLp 2 (fun i : Fin n => w i.castSucc) : EuclideanSpace ℝ (Fin n))‖) := by
    have h2 : ∀ i : Fin n, w i.castSucc =
        ‖(WithLp.toLp 2 (fun i : Fin n => w i.castSucc) : EuclideanSpace ℝ (Fin n))‖ * v i := by
      intro i
      have := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) huv
      simpa using this
    ext i
    simp only [lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.snoc_castSucc, add_sub_cancel_left]
    rw [h2 i]
    ring
  show (WithLp.toLp 2 (fun i : Fin n => _) : EuclideanSpace ℝ (Fin n)) ∈ K
  rw [key]
  exact ha ⟨_, ⟨mul_nonneg ht0 (norm_nonneg _), mul_le_one₀ ht1 (norm_nonneg _) hle⟩, rfl⟩

lemma lift_kakeya (h1 : H1) {n : ℕ} (hn : 0 < n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Kakeya.IsKakeya K) (j : ℕ) :
    ∃ S : Set (EuclideanSpace ℝ (Fin (n + j))), Kakeya.IsKakeya S ∧ dimH S ≤ dimH K + j := by
  induction j with
  | zero => exact ⟨K, hK, by simp⟩
  | succ j ih =>
    obtain ⟨S, hS, hd⟩ := ih
    refine ⟨{x : EuclideanSpace ℝ (Fin (n + j + 1)) |
      WithLp.toLp 2 (fun i : Fin (n + j) => x i.castSucc) ∈ S},
      isKakeya_cylinder (Nat.add_pos_left hn j) hS, ?_⟩
    calc dimH {x : EuclideanSpace ℝ (Fin (n + j + 1)) |
          WithLp.toLp 2 (fun i : Fin (n + j) => x i.castSucc) ∈ S}
        ≤ dimH S + 1 := h1 (n + j) S
      _ ≤ dimH K + j + 1 := by gcongr
      _ = dimH K + (j + 1 : ℕ) := by push_cast; rw [add_assoc]
end OMA.R_Kakeya_kakeya_set_conjecture_R2
end
-- STEP Kakeya.kakeya_set_conjecture.R2.H1
example : OMA.R_Kakeya_kakeya_set_conjecture_R2.H1 := by
  unfold OMA.R_Kakeya_kakeya_set_conjecture_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Kakeya.kakeya_set_conjecture.R2.H1
-- END Kakeya.kakeya_set_conjecture.R2

-- BEGIN Kaplansky.idempotent_conjecture.R1
section

-- Reduction Kaplansky.idempotent_conjecture.R1 of Kaplansky's idempotent conjecture.
-- Credit: @marcusbuffett

/-!
# Kaplansky's idempotent conjecture: unique-product groups, and the open rest

The conjecture: for a field `K` and a torsion-free group `G`, `K[G]` has no idempotents other
than `0` and `1`.

* `H1` (classical): the conjecture holds for every unique-product group `G` (`UniqueProds G`),
  a class containing all left- and bi-orderable groups (so torsion-free abelian, free and
  torsion-free nilpotent groups). There `K[G]` has no zero divisors, and `e (e - 1) = 0`.
* `H2` (open): torsion-free groups without the unique-product property.

Both are stated for `K G : Type`. `main` handles the arbitrary universes of the target: an
idempotent `a ∈ K[G]` lives in `K₀[G₀]`, where `G₀ = F(n) ⧸ ker` is the subgroup generated by
the support of `a` (as a quotient of a free group on `n` letters) and `K₀` is the fraction field
of `ℤ[X₁, …, Xₙ] ⧸ ker`, the subring generated by its coefficients; both are in `Type`, and
`K₀[G₀] → K[G]` is an injective ring map hitting `a`. Then `main` splits on `UniqueProds G₀`.
This isolates the textbook case; it is not progress on the conjecture, which `H2` keeps.
-/

namespace OMA.R_Kaplansky_idempotent_conjecture_R1

open MonoidAlgebra

universe u v

/-- Transport an idempotent of `K[G]` (any universes) to `K₀[G₀]` with `K₀ G₀ : Type`. -/
theorem transport {K : Type u} [Field K] {G : Type v} [Group G] (hG : Monoid.IsTorsionFree G)
    (a : MonoidAlgebra K G) (ha : IsIdempotentElem a) :
    ∃ (K₀ : Type) (_ : Field K₀) (G₀ : Type) (_ : Group G₀), Monoid.IsTorsionFree G₀ ∧
      ∃ a₀ : MonoidAlgebra K₀ G₀, IsIdempotentElem a₀ ∧ (a₀ = 0 → a = 0) ∧ (a₀ = 1 → a = 1) := by
  classical
  set s := a.coeff.support
  set n := s.card
  let g : Fin n → G := fun i => (s.equivFin.symm i : G)
  let φ : FreeGroup (Fin n) →* G := FreeGroup.lift g
  let κ : FreeGroup (Fin n) ⧸ φ.ker →* G := QuotientGroup.kerLift φ
  have hκ : Function.Injective κ := QuotientGroup.kerLift_injective φ
  let ψ : MvPolynomial (Fin n) ℤ →+* K :=
    MvPolynomial.eval₂Hom (Int.castRingHom K) fun i => a.coeff (g i)
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  let ι : FractionRing (MvPolynomial (Fin n) ℤ ⧸ RingHom.ker ψ) →+* K :=
    IsFractionRing.lift (RingHom.kerLift_injective ψ)
  let Φ := (mapDomainRingHom K κ).comp (mapRingHom (FreeGroup (Fin n) ⧸ φ.ker) ι)
  have hΦ : Function.Injective Φ := by
    refine (mapDomain_injective hκ).comp ?_
    rw [coe_mapRingHom]
    exact map_injective _ ι.injective
  let a₀ : MonoidAlgebra (FractionRing (MvPolynomial (Fin n) ℤ ⧸ RingHom.ker ψ))
      (FreeGroup (Fin n) ⧸ φ.ker) :=
    ∑ i : Fin n, single (QuotientGroup.mk (FreeGroup.of i))
      (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ψ) (MvPolynomial.X i)))
  have hΦa : Φ a₀ = a := by
    simp only [a₀, map_sum, Φ, RingHom.comp_apply, mapRingHom_single, mapDomainRingHom_apply,
      mapDomain_single, ι, IsFractionRing.lift_algebraMap, RingHom.kerLift_mk, κ,
      QuotientGroup.kerLift_mk, φ, FreeGroup.lift_apply_of, ψ, MvPolynomial.eval₂Hom_X']
    conv_rhs => rw [← sum_coeff_single a]
    rw [Finsupp.sum, ← Finset.sum_coe_sort s]
    exact Equiv.sum_comp s.equivFin.symm (fun x : s => single (x : G) (a.coeff x))
  refine ⟨_, inferInstance, _, inferInstance, ?_, a₀, ?_, ?_, ?_⟩
  · intro x hx hfin
    refine hG (κ x) (fun h => hx (hκ (h.trans κ.map_one.symm))) ?_
    obtain ⟨m, hm, hpow⟩ := (isOfFinOrder_iff_pow_eq_one).mp hfin
    exact (isOfFinOrder_iff_pow_eq_one).mpr ⟨m, hm, by rw [← map_pow, hpow, map_one]⟩
  · exact hΦ (by rw [map_mul, hΦa]; exact ha)
  · intro h; rw [← hΦa, h, map_zero]
  · intro h; rw [← hΦa, h, map_one]

/-- Unique-product groups: `K[G]` has only the trivial idempotents. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (G : Type) [Group G], UniqueProds G →
    ∀ a : MonoidAlgebra K G, IsIdempotentElem a → a = 0 ∨ a = 1

/-- The open part: torsion-free groups without unique products. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (G : Type) [Group G], Monoid.IsTorsionFree G → ¬ UniqueProds G →
    ∀ a : MonoidAlgebra K G, IsIdempotentElem a → a = 0 ∨ a = 1
end OMA.R_Kaplansky_idempotent_conjecture_R1
end
-- STEP Kaplansky.idempotent_conjecture.R1.H1
example : OMA.R_Kaplansky_idempotent_conjecture_R1.H1 := by
  unfold OMA.R_Kaplansky_idempotent_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Kaplansky.idempotent_conjecture.R1.H1
-- END Kaplansky.idempotent_conjecture.R1

-- BEGIN KaplanskyUInvariant.u_invariant_values.variants.karpenko.R1
section

/-! Reduction of Karpenko's theorem on values of the u-invariant to Merkurjev's theorem for
positive even integers (H1) and the odd case n >= 9 with n + 1 and n + 3 not powers of 2 (H2),
ruling out n in {0, 1, 3, 5, 7} directly in `main`. -/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1

open KaplanskyUInvariant

/-- Merkurjev (1991): every positive even integer is a u-invariant. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → n ≠ 0 → IsUInvariant n

/-- Odd case of Karpenko's theorem: every odd integer n >= 9 such that neither n + 1 nor n + 3
is a power of 2 is a u-invariant. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 9 ≤ n → (∀ r, 2 ^ r ≠ n + 1) → (∀ r, 2 ^ r ≠ n + 3) → IsUInvariant n
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1
end
-- STEP KaplanskyUInvariant.u_invariant_values.variants.karpenko.R1.H1
example : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1.H1 := by
  unfold OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP KaplanskyUInvariant.u_invariant_values.variants.karpenko.R1.H1
-- END KaplanskyUInvariant.u_invariant_values.variants.karpenko.R1

-- BEGIN KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2
section

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2

open KaplanskyUInvariant

/-- Passing from a witness field to its Laurent series field doubles the invariant.
    See `ku_step` in the external formal proof linked from the upstream powers-of-two theorem. -/
def H1 : Prop := ∀ m : ℕ, IsUInvariant m → IsUInvariant (2 * m)

/-- Even seeds whose halves are excluded from Karpenko's theorem. All other even
    dimensions can be obtained by doubling an admissible smaller dimension. -/
def H2 : Prop := ∀ m : ℕ, 0 < m →
    ((∃ r : ℕ, 2 ^ r = m + 1) ∨ (∃ r : ℕ, 2 ^ r = m + 3)) → IsUInvariant (2 * m)

/-- The odd dimensions allowed by Karpenko's two exclusions. -/
def H3 : Prop := ∀ n : ℕ, Odd n →
    (∀ r : ℕ, 2 ^ r ≠ n + 1) → (∀ r : ℕ, 2 ^ r ≠ n + 3) → IsUInvariant n
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2
end
-- STEP KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H1
example : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2.H1 := by
  unfold OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H1
-- STEP KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H2
example : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2.H2 := by
  unfold OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H2
-- END KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2

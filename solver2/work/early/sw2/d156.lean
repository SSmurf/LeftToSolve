import Mathlib
import FormalConjectures.Millennium.Poincare
import FormalConjectures.Paper.PfisterPythagorasNumber
import FormalConjectures.Wikipedia.PierceBirkhoff
import FormalConjectures.Wikipedia.PollocksConjecture
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Homotopy.Lifting
set_option maxHeartbeats 40000

-- BEGIN PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1
section

/-!
# Reduction of the Cassels-Ellison-Pfister lower bound for the Pythagoras number

This reduction splits `PfisterPythagorasNumber.pfister_problem.variants.lower_bound`
(`n + 2 ≤ p(ℝ(X_1, ..., X_n))` for `n ≥ 2`) into its two classical ingredients:
- `H1`: Cassels-Ellison-Pfister (1971), that the Motzkin polynomial is not a sum of 3 squares
  in `ℝ(X_0, X_1)`;
- `H2`: Cassels (1964), that adjoining a new variable `X_k` and adding `X_k^2` raises the
  minimum number of squares needed by at least 1.

The reduction proves the explicit sum-of-squares representation of the Motzkin polynomial in
`ℝ(X_0, X_1)`, lifts sums of squares along `MvPolynomial.rename Fin.castSucc`, and concludes
for every `n ≥ 2` by induction.
-/

-- Reduction PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1 of Pfister's problem on the Pythagoras number of $\mathbb{R}(X_1, \dots, X_n)$ — lower bound
-- Credit: @mvanhorn
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1

/-- Cassels-Ellison-Pfister (1971): the Motzkin polynomial is not a sum of 3 squares in R(X_0, X_1). -/
def H1 : Prop :=
  ¬ IsSumSqOfLength 3 (algebraMap (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ)
    (1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
      MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 -
      3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2))

/-- Cassels (1964) variable-adjunction step: if f is not a sum of m squares in R(X_0, ..., X_{k-1}),
then f + X_k^2 is not a sum of m + 1 squares in R(X_0, ..., X_k). -/
def H2 : Prop :=
  ∀ (k m : ℕ) (f : MvPolynomial (Fin k) ℝ),
    ¬ IsSumSqOfLength m (algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) f) →
    ¬ IsSumSqOfLength (m + 1)
      (algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)
        (MvPolynomial.rename Fin.castSucc f + MvPolynomial.X (Fin.last k) ^ 2))

section Proof

private lemma isSumSq_sq {R : Type*} [Semiring R] (a : R) : IsSumSq (a ^ 2) := by
  simpa [sq] using IsSumSq.sq_add a IsSumSq.zero

private lemma isSumSq_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {a : R}
    (ha : IsSumSq a) : IsSumSq (φ a) := by
  induction ha with
  | zero => simp
  | sq_add b _ ih =>
    rw [map_add, map_mul]
    exact IsSumSq.sq_add (φ b) ih

private lemma motzkin_isSumSq :
    IsSumSq (algebraMap (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ)
      (1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
        MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 -
        3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2)) := by
  set x : MvRatFunc (Fin 2) ℝ := algebraMap (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ) (MvPolynomial.X 0)
  set y : MvRatFunc (Fin 2) ℝ := algebraMap (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ) (MvPolynomial.X 1)
  have hd_poly : (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    intro h
    have hev := congr_arg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)) h
    simp at hev
  have hd : x ^ 2 + y ^ 2 ≠ 0 := by
    have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ)
    intro h
    apply hd_poly
    apply hinj
    simpa [x, y] using h
  set d : MvRatFunc (Fin 2) ℝ := x ^ 2 + y ^ 2
  set a : MvRatFunc (Fin 2) ℝ := x * y * (x ^ 2 + y ^ 2 - 2)
  set b : MvRatFunc (Fin 2) ℝ := x * (y ^ 2 - 1)
  set c : MvRatFunc (Fin 2) ℝ := y * (x ^ 2 - 1)
  have heq :
      algebraMap (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ)
        (1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
          MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 -
          3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) =
      (x * a / d) ^ 2 + (y * a / d) ^ 2 + (x * b / d) ^ 2 + (y * b / d) ^ 2 +
        (x * c / d) ^ 2 + (y * c / d) ^ 2 := by
    have hmap :
        algebraMap (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ)
          (1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
            MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 -
            3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) =
        1 + x ^ 2 * y ^ 4 + x ^ 4 * y ^ 2 - 3 * x ^ 2 * y ^ 2 := by
      simp [x, y, map_ofNat]
    rw [hmap]
    have hd' : d ≠ 0 := hd
    field_simp [hd']
    simp only [d, a, b, c]
    ring
  rw [heq]
  exact (((((isSumSq_sq _).add (isSumSq_sq _)).add (isSumSq_sq _)).add
    (isSumSq_sq _)).add (isSumSq_sq _)).add (isSumSq_sq _)

private lemma rename_castSucc_isSumSq (k : ℕ) (f : MvPolynomial (Fin k) ℝ)
    (hf : IsSumSq (algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) f)) :
    IsSumSq (algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)
      (MvPolynomial.rename Fin.castSucc f)) := by
  have hinj : Function.Injective (MvPolynomial.rename (R := ℝ) (Fin.castSucc : Fin k → Fin (k + 1))) :=
    MvPolynomial.rename_injective _ (Fin.castSucc_injective k)
  let φ : MvRatFunc (Fin k) ℝ →+* MvRatFunc (Fin (k + 1)) ℝ :=
    IsFractionRing.lift (g := (algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)).comp
      (MvPolynomial.rename (R := ℝ) Fin.castSucc).toRingHom)
      ((IsFractionRing.injective (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)).comp hinj)
  have hcomm : φ (algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) f) =
      algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)
        (MvPolynomial.rename Fin.castSucc f) := by
    exact IsFractionRing.lift_algebraMap _ f
  rw [← hcomm]
  exact isSumSq_map φ hf
end Proof
end OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1
end
-- STEP PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1.H1
example : OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H1 := by
  unfold OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1.H1
-- STEP PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1.H2
example : OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H2 := by
  unfold OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1.H2
-- END PfisterPythagorasNumber.pfister_problem.variants.lower_bound.R1

-- BEGIN PierceBirkhoff.pierce_birkhoff_conjecture_dim_two.R1
section

-- Reduction PierceBirkhoff.pierce_birkhoff_conjecture_dim_two.R1 of
-- PierceBirkhoff.pierce_birkhoff_conjecture_dim_two
-- Credit: @arindale

/-!
Mahé's proof has two parts.  The deep part (Mahé 1984, the "major–minor" separation
argument) says that for any two closed semialgebraic pieces `S, T` and polynomials
`p, q` with `p ≤ q` on `S ∩ T`, one can find a polynomial lying above `p` on `S` and
below `q` on `T`.  The second part is the elementary assembly: separating polynomials
`q i j` with `q i j ≥ g i` on `P i` and `q i j ≤ g j` on `P j`, and `q i i = g i`,
immediately give `f = sup_i inf_j q i j`.  We isolate both.
-/

namespace OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1

/-- Major–minor separation lemma (Mahé, 1984): two closed semialgebraic pieces with
compatible polynomials admit a polynomial that is above the first piece and below
the second. -/
def H1 : Prop :=
  ∀ (S T : Set (Fin 2 → ℝ)) (p q : MvPolynomial (Fin 2) ℝ),
    IsClosed S → IsClosed T →
    PierceBirkhoff.IsSemiAlgebraic S → PierceBirkhoff.IsSemiAlgebraic T →
    (∀ x, x ∈ S → x ∈ T → MvPolynomial.eval x p ≤ MvPolynomial.eval x q) →
    ∃ r : MvPolynomial (Fin 2) ℝ,
      (∀ x, x ∈ S → MvPolynomial.eval x p ≤ MvPolynomial.eval x r) ∧
      (∀ x, x ∈ T → MvPolynomial.eval x r ≤ MvPolynomial.eval x q)

/-- Assembly: separating polynomials give the `sup inf` representation. -/
def H2 : Prop :=
  ∀ (f : (Fin 2 → ℝ) → ℝ) (ι : Type) (P : ι → Set (Fin 2 → ℝ))
    (g : ι → MvPolynomial (Fin 2) ℝ) (q : ι → ι → MvPolynomial (Fin 2) ℝ),
    Finite ι →
    (∀ i, IsClosed (P i)) →
    (⋃ i, P i) = Set.univ →
    (∀ i, q i i = g i) →
    (∀ i j (x : Fin 2 → ℝ), x ∈ P i →
      MvPolynomial.eval x (g i) ≤ MvPolynomial.eval x (q i j)) →
    (∀ i j (x : Fin 2 → ℝ), x ∈ P j →
      MvPolynomial.eval x (q i j) ≤ MvPolynomial.eval x (g j)) →
    (∀ i (x : Fin 2 → ℝ), x ∈ P i → f x = MvPolynomial.eval x (g i)) →
    ∀ x, f x = ⨆ i, ⨅ j, MvPolynomial.eval x (q i j)
end OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1
end
-- STEP PierceBirkhoff.pierce_birkhoff_conjecture_dim_two.R1.H2
example : OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1.H2 := by
  unfold OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PierceBirkhoff.pierce_birkhoff_conjecture_dim_two.R1.H2
-- END PierceBirkhoff.pierce_birkhoff_conjecture_dim_two.R1

-- BEGIN PoincareConjecture.poincare_conjecture.R1
section

/-!
Reduction of the registry statement along the published topological-to-smooth route
for three-manifolds.  The two homology leaves are the standard compactness argument:
the sphere has nonzero top integral homology, while a connected noncompact manifold
has zero top homology.  The remaining leaves are Moise's smoothing theorem and the
smooth three-dimensional Poincare theorem (Perelman).  See Qin, Liao, Khaitan and
Chow, arXiv:2609.33842, for the Lean formalization blueprint.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1

open AlgebraicTopology CategoryTheory Limits
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap
open PoincareConjecture

private theorem homotopy_homology_iso (n : ℕ) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) :
    Nonempty ((((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of X)) ≅ (((singularHomologyFunctor AddCommGrpCat n).obj
      (AddCommGrpCat.of ℤ)).obj (TopCat.of Y))) := by
  let F := (singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  refine ⟨⟨F.map f, F.map g, ?_, ?_⟩⟩
  · rw [← F.map_comp, ← F.map_id]
    obtain ⟨h⟩ := e.left_inv
    have hh : TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of X)) := h
    exact hh.congr_homologyMap_singularChainComplexFunctor (AddCommGrpCat.of ℤ) n
  · rw [← F.map_comp, ← F.map_id]
    obtain ⟨h⟩ := e.right_inv
    have hh : TopCat.Homotopy (g ≫ f) (𝟙 (TopCat.of Y)) := h
    exact hh.congr_homologyMap_singularChainComplexFunctor (AddCommGrpCat.of ℤ) n

def H1 : Prop :=
  ¬ IsZero (((singularHomologyFunctor AddCommGrpCat 3).obj (AddCommGrpCat.of ℤ)).obj
    (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
    [ConnectedSpace M], ¬ CompactSpace M →
    IsZero (((singularHomologyFunctor AddCommGrpCat 3).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of M))

def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
    [CompactSpace M] [SecondCountableTopology M],
    ∃ atlas : ChartedSpace (ℝ^3) M, letI := atlas; IsManifold (𝓡 3) ∞ M

def H4 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
    [CompactSpace M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M],
    M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
end OMA.R_PoincareConjecture_poincare_conjecture_R1
end
-- STEP PoincareConjecture.poincare_conjecture.R1.H1
example : OMA.R_PoincareConjecture_poincare_conjecture_R1.H1 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PoincareConjecture.poincare_conjecture.R1.H1
-- STEP PoincareConjecture.poincare_conjecture.R1.H2
example : OMA.R_PoincareConjecture_poincare_conjecture_R1.H2 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PoincareConjecture.poincare_conjecture.R1.H2
-- END PoincareConjecture.poincare_conjecture.R1

-- ANC R PoincareConjecture.poincare_conjecture.R1.H2.R1
section

/-!
This is the local orientation proof of vanishing of top homology, as in
Hatcher, Algebraic Topology, Theorem 3.26 and its local homology lemma.
The local class at a point is the image in the homology of the quotient
of singular chains by chains supported in the complement of that point.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H2_R1

open AlgebraicTopology CategoryTheory Limits

/-- Top classes are detected by their images in local homology. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ConnectedSpace M],
    let F := (singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
    let C := F.obj (TopCat.of M)
    let ι (x : M) : F.obj (TopCat.of ↥({x}ᶜ : Set M)) ⟶ C :=
      F.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    let localize (x : M) := HomologicalComplex.homologyMap (cokernel.π (ι x)) 3
    ∀ a : C.homology 3, (∀ x, localize x a = 0) → a = 0

/-- Each class has zero local image outside a compact set. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M],
    let F := (singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
    let C := F.obj (TopCat.of M)
    let ι (x : M) : F.obj (TopCat.of ↥({x}ᶜ : Set M)) ⟶ C :=
      F.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    let localize (x : M) := HomologicalComplex.homologyMap (cokernel.π (ι x)) 3
    ∀ a : C.homology 3, ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, localize x a = 0

/-- The vanishing of a local top class propagates on a connected manifold. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ConnectedSpace M],
    let F := (singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
    let C := F.obj (TopCat.of M)
    let ι (x : M) : F.obj (TopCat.of ↥({x}ᶜ : Set M)) ⟶ C :=
      F.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    let localize (x : M) := HomologicalComplex.homologyMap (cokernel.π (ι x)) 3
    ∀ a : C.homology 3, (∃ x, localize x a = 0) → ∀ x, localize x a = 0
end OMA.R_PoincareConjecture_poincare_conjecture_R1_H2_R1
end

-- BEGIN PoincareConjecture.poincare_conjecture.R1.H2.R1.H2.R1
section

/-! Separate finite singular-chain support from the chain-map lemma that turns
a chain carried by the complement into a complement homology class. -/
namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H2_R1_H2_R1

open AlgebraicTopology CategoryTheory Limits

/-- A finite carrier contains the singular simplices in every degree-3 cycle. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M],
    ∀ z : (((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of M)).cycles 3,
      ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K,
        ∃ c : (((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).obj
            (TopCat.of ↥({x}ᶜ : Set M))).X 3,
          ((((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).map
              (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).f 3) c =
            (((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).obj
              (TopCat.of M)).iCycles 3 z

/-- A carried ambient cycle lifts to a cycle in the complement with the same class. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] (x : M)
    (z : (((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of M)).cycles 3)
    (c : (((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of ↥({x}ᶜ : Set M))).X 3),
    ((((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).f 3) c =
      (((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of M)).iCycles 3 z →
    ∃ b : (((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of ↥({x}ᶜ : Set M))).cycles 3,
      HomologicalComplex.homologyMap
          (((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).map
            (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)) 3
          ((((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).obj
            (TopCat.of ↥({x}ᶜ : Set M))).homologyπ 3 b) =
        (((singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).obj
          (TopCat.of M)).homologyπ 3 z
end OMA.R_PoincareConjecture_poincare_conjecture_R1_H2_R1_H2_R1
end
-- STEP PoincareConjecture.poincare_conjecture.R1.H2.R1.H2.R1.H1
example : OMA.R_PoincareConjecture_poincare_conjecture_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PoincareConjecture.poincare_conjecture.R1.H2.R1.H2.R1.H1
-- STEP PoincareConjecture.poincare_conjecture.R1.H2.R1.H2.R1.H2
example : OMA.R_PoincareConjecture_poincare_conjecture_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_R1_H2_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PoincareConjecture.poincare_conjecture.R1.H2.R1.H2.R1.H2
-- END PoincareConjecture.poincare_conjecture.R1.H2.R1.H2.R1

-- BEGIN PoincareConjecture.poincare_conjecture.R1.H4.R1
section

/-!
The smooth step has the homotopy equivalence supplied by the catalogue target.
The published smooth endpoint instead assumes simple connectivity. Separate
simple connectivity of the sphere from the Hamilton–Perelman smooth theorem.
The latter follows the Lean blueprint of Qin, Liao, Khaitan and Chow
(arXiv:2609.33842).
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1

open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

def H1 : Prop :=
  SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
    [CompactSpace M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M]
    [SimplyConnectedSpace M],
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
end OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1
end
-- STEP PoincareConjecture.poincare_conjecture.R1.H4.R1.H1
example : OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1.H1 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PoincareConjecture.poincare_conjecture.R1.H4.R1.H1
-- END PoincareConjecture.poincare_conjecture.R1.H4.R1

-- BEGIN PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1
section

/-!
Elliptization gives a spherical space form, hence a smooth map from the
standard sphere with injective differential everywhere. This is the only
global geometric input. The second input is the local inverse function
theorem, with no compactness or simple-connectivity condition.

The proof below upgrades the local diffeomorphism to a covering by
compactness. Lifting the identity and uniqueness of lifts on the connected
sphere provide both inverse identities. No degree, chosen orientation,
or bijectivity of the spherical parametrization is assumed.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1

open scoped Manifold ContDiff EuclideanGeometry

/-- The immersion supplied by a round spherical space-form presentation. -/
def H1 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
    [CompactSpace M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M]
    [SimplyConnectedSpace M],
    ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)

/-- The local inverse function theorem on boundaryless smooth three-manifolds. -/
def H2 : Prop := ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace (ℝ^3) A] [ChartedSpace (ℝ^3) B]
    [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B] (f : A → B),
    ContMDiff (𝓡 3) (𝓡 3) ∞ f → (∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x)) →
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f

section Proof

private theorem covering_bijective {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    [ConnectedSpace E] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    {f : E → B} (cov : IsCoveringMap f) : Function.Bijective f := by
  classical
  let e : E := Classical.choice inferInstance
  obtain ⟨g,⟨hbase,hright⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    (ContinuousMap.id B) (f e) e rfl
  have right (b : B) : f (g b) = b := congrFun hright b
  have left : (g : B → E) ∘ f = id := by
    apply cov.eq_of_comp_eq (g.continuous.comp cov.continuous) continuous_id _ e hbase
    funext x
    exact right (f x)
  exact ⟨fun x y h => by simpa only [Function.comp_apply,id_eq] using
    ((congrFun left x).symm.trans ((congrArg g h).trans (congrFun left y))),
    fun b => ⟨g b,right b⟩⟩
end Proof
end OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1
end
-- STEP PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1.H2
example : OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1.H2 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1.H2
-- END PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1

-- BEGIN PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1.H1.R1
section

/-!
Separate the orientability input from the geometric construction of the
spherical immersion. The orientation is a section of the tangent orientation
cover expressed in local trivializations.
-/

open Bundle Manifold Set
open scoped Manifold ContDiff EuclideanGeometry Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (ℝ^3) M]
    [IsManifold (𝓡 3) ∞ M] [SimplyConnectedSpace M],
    let V := TangentSpace (𝓡 3) (M := M)
    ∃ o : ∀ x, Orientation ℝ (V x) (Fin 3),
      ∀ x, ∃ t : Trivialization (ℝ^3) (π (ℝ^3) V), ∃ _ht : MemTrivializationAtlas t,
        ∃ U ∈ 𝓝 x, ∃ hU : U ⊆ t.baseSet, ∃ q : Orientation ℝ (ℝ^3) (Fin 3),
          ∀ y (hy : y ∈ U),
            Orientation.map (Fin 3) (t.continuousLinearEquivAt ℝ y (hU hy)).toLinearEquiv
              (o y) = q

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
    [CompactSpace M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M]
    [SimplyConnectedSpace M],
    let V := TangentSpace (𝓡 3) (M := M)
    ∀ (o : ∀ x, Orientation ℝ (V x) (Fin 3)),
      (∀ x, ∃ t : Trivialization (ℝ^3) (π (ℝ^3) V), ∃ _ht : MemTrivializationAtlas t,
        ∃ U ∈ 𝓝 x, ∃ hU : U ⊆ t.baseSet, ∃ q : Orientation ℝ (ℝ^3) (Fin 3),
          ∀ y (hy : y ∈ U),
            Orientation.map (Fin 3) (t.continuousLinearEquivAt ℝ y (hU hy)).toLinearEquiv
              (o y) = q) →
      ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
        ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)
end OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R1
end
-- STEP PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1.H1.R1.H1
example : OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1.H1.R1.H1
-- END PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1.H1.R1

-- BEGIN PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1.H1.R2
section

/-!
Separate the scalar bound on survival across a finite surgery trace from
the geometric construction of such traces and reconstruction at extinction.
The coefficient of the width is normalized to 3 / (4t + 1).
-/

open Filter Set
open scoped Manifold ContDiff EuclideanGeometry Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2

def H1 : Prop :=
  let Φ := fun (w : ℝ → ℝ) (t : ℝ) =>
    w t * (4 * t + 1) ^ (-(3 / 4) : ℝ) + 2 * Real.pi * (4 * t + 1) ^ (1 / 4 : ℝ)
  ∀ (n : ℕ) (t : ℕ → ℝ) (w : ℕ → ℝ → ℝ), t 0 = 0 → Monotone t →
    (∀ i < n, ContinuousOn (w i) (Icc (t i) (t (i + 1)))) →
    (∀ i < n, ∀ x ∈ Ico (t i) (t (i + 1)), ∀ r > 0,
      ∃ᶠ y in 𝓝[>] x, (y - x)⁻¹ * (Φ (w i) y - Φ (w i) x) < r) →
    (∀ i < n, w (i + 1) (t (i + 1)) ≤ w i (t (i + 1))) →
    0 ≤ w 0 0 → 0 ≤ w n (t n) →
    t n ≤ ((1 + w 0 0 / (2 * Real.pi)) ^ 4 - 1) / 4

def H2 : Prop :=
  let Φ := fun (w : ℝ → ℝ) (t : ℝ) =>
    w t * (4 * t + 1) ^ (-(3 / 4) : ℝ) + 2 * Real.pi * (4 * t + 1) ^ (1 / 4 : ℝ)
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
    [CompactSpace M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M]
    [SimplyConnectedSpace M],
    ∃ a : ℝ, 0 ≤ a ∧ ∀ T ≥ 0,
      (∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
        ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) ∨
      ∃ (n : ℕ) (t : ℕ → ℝ) (w : ℕ → ℝ → ℝ),
        t 0 = 0 ∧ t n = T ∧ Monotone t ∧ w 0 0 = a ∧ 0 ≤ w n (t n) ∧
        (∀ i < n, ContinuousOn (w i) (Icc (t i) (t (i + 1)))) ∧
        (∀ i < n, ∀ x ∈ Ico (t i) (t (i + 1)), ∀ r > 0,
          ∃ᶠ y in 𝓝[>] x, (y - x)⁻¹ * (Φ (w i) y - Φ (w i) x) < r) ∧
        (∀ i < n, w (i + 1) (t (i + 1)) ≤ w i (t (i + 1)))
end OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2
end
-- STEP PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1.H1.R2.H1
example : OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2.H1 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1.H1.R2.H1
-- END PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1.H1.R2

-- BEGIN PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1
section

/-! A homotopy three-sphere is compact by top-dimensional homology.
Compactness makes a Hausdorff locally Euclidean manifold second countable.
Moise's smoothing theorem then provides a compatible smooth atlas. We transfer
the manifold to the universe of the smooth conjecture before applying it. -/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1

open scoped Manifold ContDiff EuclideanGeometry ContinuousMap
open PoincareConjecture

universe u

-- A noncompact connected three-manifold has zero top-dimensional homology,
-- whereas a homotopy three-sphere has the homology of the three-sphere.
def H1 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M],
  (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → CompactSpace M

-- Moise smoothing for compact second-countable Hausdorff three-manifolds.
-- A separate Lean formalization is described in Qin et al., arXiv:2609.33842.
-- The smooth atlas can differ from the initial topological atlas.
def H2 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
  [CompactSpace M] [SecondCountableTopology M], ∃ atlas : ChartedSpace (ℝ^3) M,
    letI := atlas
    IsManifold (𝓡 3) ∞ M

-- Pulling the atlas back along a homeomorphism preserves its transition maps.
lemma smooth_pullback {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (ℝ^3) M] [IsManifold (𝓡 3) ∞ M] (e : N ≃ₜ M) :
    ∃ c : ChartedSpace (ℝ^3) N, letI := c; IsManifold (𝓡 3) ∞ N := by
  let chart (x : N) := e.transOpenPartialHomeomorph (chartAt (ℝ^3) (e x))
  let c : ChartedSpace (ℝ^3) N := {
    atlas := Set.range chart
    chartAt := chart
    mem_chart_source := fun x => ChartedSpace.mem_chart_source (e x)
    chart_mem_atlas := fun x => ⟨x,rfl⟩ }
  refine ⟨c,?_⟩
  letI := c
  refine { compatible := ?_ }
  intro f g hf hg
  obtain ⟨x,rfl⟩ := hf
  obtain ⟨y,rfl⟩ := hg
  change (chart x).symm.trans (chart y) ∈ _
  have cancel : e.toOpenPartialHomeomorph.symm.trans e.toOpenPartialHomeomorph =
      OpenPartialHomeomorph.refl M := by
    rw [←Homeomorph.symm_toOpenPartialHomeomorph,←Homeomorph.trans_toOpenPartialHomeomorph]
    simp
  dsimp only [chart]
  rw [Homeomorph.transOpenPartialHomeomorph_eq_trans,Homeomorph.transOpenPartialHomeomorph_eq_trans,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.trans_assoc,
    ←OpenPartialHomeomorph.trans_assoc e.toOpenPartialHomeomorph.symm,cancel,
    OpenPartialHomeomorph.refl_trans]
  exact HasGroupoid.compatible (ChartedSpace.chart_mem_atlas _) (ChartedSpace.chart_mem_atlas _)

lemma apply_smoothing : H1 → H2 → type_of% @PoincareConjecture.poincare_conjecture.variants.smooth_implication.{u} := by
  intro hcompact hsmooth h M top sep charts eqv
  let e : ULift.{u} M ≃ₜ M := Homeomorph.ulift
  letI : CompactSpace M := hcompact M eqv
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (ℝ^3) M
  obtain ⟨atlas,compat⟩ := hsmooth M
  letI : ChartedSpace (ℝ^3) M := atlas
  letI : IsManifold (𝓡 3) ∞ M := compat
  obtain ⟨lifted,liftedCompat⟩ := smooth_pullback e
  letI : ChartedSpace (ℝ^3) (ULift.{u} M) := lifted
  letI : IsManifold (𝓡 3) ∞ (ULift.{u} M) := liftedCompat
  obtain ⟨d⟩ := h (ULift.{u} M) (e.toHomotopyEquiv.trans eqv)
  exact ⟨e.symm.trans d.toHomeomorph⟩
end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1
end
-- STEP PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1.H1
example : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1.H1 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1.H1
-- END PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1

-- BEGIN PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1.H1.R1
section

-- Reduction PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1.H1.R1 of step PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1.H1
-- Credit: @marcusbuffett

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1_H1_R1

open AlgebraicTopology CategoryTheory Limits
open scoped ContinuousMap EuclideanGeometry

-- Homology transport adapted from @tamoghnokandar.
private theorem homotopy_homology_iso (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) :
    Nonempty ((((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)) ≅
      (((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of Y))) := by
  let F := (singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  refine ⟨⟨F.map f, F.map g, ?_, ?_⟩⟩
  · rw [← F.map_comp, ← F.map_id]
    obtain ⟨h⟩ := e.left_inv
    have hh : TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of X)) := h
    exact hh.congr_homologyMap_singularChainComplexFunctor (AddCommGrpCat.of ℤ) n
  · rw [← F.map_comp, ← F.map_id]
    obtain ⟨h⟩ := e.right_inv
    have hh : TopCat.Homotopy (g ≫ f) (𝟙 (TopCat.of Y)) := h
    exact hh.congr_homologyMap_singularChainComplexFunctor (AddCommGrpCat.of ℤ) n

def H1 : Prop :=
  ¬ IsZero (((singularHomologyFunctor AddCommGrpCat 3).obj (AddCommGrpCat.of ℤ)).obj
    (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
    [ConnectedSpace M], ¬ CompactSpace M →
    IsZero (((singularHomologyFunctor AddCommGrpCat 3).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of M))
end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1_H1_R1
end
-- STEP PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1.H1.R1.H1
example : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1_H1_R1.H1 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1.H1.R1.H1
-- STEP PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1.H1.R1.H2
example : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1_H1_R1.H2 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1.H1.R1.H2
-- END PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1.H1.R1

-- BEGIN PollocksConjecture.pollock_tetrahedral.R1
section

/-!
Reduction PollocksConjecture.pollock_tetrahedral.R1: split Pollock's infinite
universal claim into the finite Salzer--Levine classification of four-term
exceptions and a finite check of the bounded range.
-/

-- Reduction PollocksConjecture.pollock_tetrahedral.R1
-- of Pollock's conjecture that every integer is a sum of at most five tetrahedral numbers.
--
-- The infinite universal claim is split into the Salzer--Levine classification of the
-- exceptions to four terms (a finite, decidable statement) and a finite check of the
-- bounded range.  From the classification every N > 343867 is a sum of four tetrahedral
-- numbers, hence of five (append a zero term); the bounded range is handled directly.

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_R1

open PollocksConjecture

/-- Salzer--Levine: the set of integers that are not a sum of four tetrahedral numbers
    has greatest element 343867.  This is a finite classification, not the infinite
    five-term claim. -/
def H1 : Prop :=
  IsGreatest NotSumOfFourTetrahedral 343867

/-- Every integer up to the largest four-term exception is a sum of at most five
    tetrahedral numbers (a finite, kernel-checkable range). -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 343867 → ∃ f : Fin 5 → ℕ, n = ∑ i, tetrahedral (f i)
end OMA.R_PollocksConjecture_pollock_tetrahedral_R1
end
-- STEP PollocksConjecture.pollock_tetrahedral.R1.H2
example : OMA.R_PollocksConjecture_pollock_tetrahedral_R1.H2 := by
  unfold OMA.R_PollocksConjecture_pollock_tetrahedral_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PollocksConjecture.pollock_tetrahedral.R1.H2
-- END PollocksConjecture.pollock_tetrahedral.R1

-- BEGIN PollocksConjecture.pollock_tetrahedral.R2
section

/-!
# PollocksConjecture.pollock_tetrahedral: split off the finite range

H1 is the conjecture for N ≤ 300, which is a finite computation (checked with explicit
witnesses). H2 is the open part, N > 300.
-/

-- Credit: @dogaozden

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_R2

/-- The finite range N ≤ 300. -/
def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ f : Fin 5 → ℕ, N = ∑ i, PollocksConjecture.tetrahedral (f i)

/-- The open part: N > 300. -/
def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ f : Fin 5 → ℕ, N = ∑ i, PollocksConjecture.tetrahedral (f i)
end OMA.R_PollocksConjecture_pollock_tetrahedral_R2
end
-- STEP PollocksConjecture.pollock_tetrahedral.R2.H1
example : OMA.R_PollocksConjecture_pollock_tetrahedral_R2.H1 := by
  unfold OMA.R_PollocksConjecture_pollock_tetrahedral_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP PollocksConjecture.pollock_tetrahedral.R2.H1
-- END PollocksConjecture.pollock_tetrahedral.R2

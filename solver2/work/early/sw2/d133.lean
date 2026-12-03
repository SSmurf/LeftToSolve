import Mathlib
import FormalConjectures.GreensOpenProblems.«66»
import FormalConjectures.GreensOpenProblems.«68»
import FormalConjectures.GreensOpenProblems.«69»
import FormalConjectures.GreensOpenProblems.«70»
import FormalConjectures.GreensOpenProblems.«72»
import FormalConjectures.GreensOpenProblems.«75»
import FormalConjectures.GreensOpenProblems.«76»
import FormalConjectures.GreensOpenProblems.«86»
set_option maxHeartbeats 40000

-- BEGIN Green66.green_66.R1
section

-- Credit: @PetrouilFan
-- Reduction of Green's problem 66.  The weak bound with an arbitrary positive
-- constant is already proved upstream (variants.trivial_bound).  The genuinely
-- open content is strengthening that constant to 1/10, isolated as H2.

open Filter Set

namespace OMA.R_Green66_green_66_R1

-- Upstream-proved weak bound: some interval of width C * X^(1/4) works.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧
      (n : ℝ) ∈ Set.Icc (X - C * X ^ (1 / 4 : ℝ)) X

-- Open core: the constant can always be improved to 1/10.
def H2 : Prop :=
  ∀ C : ℝ, 0 < C →
    (∀ᶠ X : ℝ in atTop,
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧
        (n : ℝ) ∈ Set.Icc (X - C * X ^ (1 / 4 : ℝ)) X) →
    ∀ᶠ X : ℝ in atTop,
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧
        (n : ℝ) ∈ Set.Icc (X - (1 / 10 : ℝ) * X ^ (1 / 4 : ℝ)) X
end OMA.R_Green66_green_66_R1
end
-- STEP Green66.green_66.R1.H1
example : OMA.R_Green66_green_66_R1.H1 := by
  unfold OMA.R_Green66_green_66_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green66.green_66.R1.H1
-- END Green66.green_66.R1

-- BEGIN Green68.green_68.variants.voloch.R1
section

-- Credit: @marcusbuffett
namespace OMA.R_Green68_green_68_variants_voloch_R1
open Green68 MvPolynomial

/-- The local six-point conic criterion for an arc of Voloch's size. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ A : Finset (Fin 2 → ZMod p),
    MeetsLinesInAtMost 2 A → (44 : ℝ) / 45 * p + 8 / 9 < A.card →
    ∀ S ⊆ A, S.card ≤ 6 → ∃ F : MvPolynomial (Fin 2) (ZMod p),
      F ≠ 0 ∧ F.totalDegree ≤ 2 ∧ ∀ a ∈ S, eval a F = 0

/-- A finite configuration lies on one conic once every subset of at most six
points lies on some conic. Six is the dimension of the space of plane quadrics. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 2 → ZMod p)),
    (∀ S ⊆ A, S.card ≤ 6 → ∃ F : MvPolynomial (Fin 2) (ZMod p),
      F ≠ 0 ∧ F.totalDegree ≤ 2 ∧ ∀ a ∈ S, eval a F = 0) →
    ∃ F : MvPolynomial (Fin 2) (ZMod p),
      F ≠ 0 ∧ F.totalDegree ≤ 2 ∧ ∀ a ∈ A, eval a F = 0
end OMA.R_Green68_green_68_variants_voloch_R1
end
-- STEP Green68.green_68.variants.voloch.R1.H1
example : OMA.R_Green68_green_68_variants_voloch_R1.H1 := by
  unfold OMA.R_Green68_green_68_variants_voloch_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green68.green_68.variants.voloch.R1.H1
-- STEP Green68.green_68.variants.voloch.R1.H2
example : OMA.R_Green68_green_68_variants_voloch_R1.H2 := by
  unfold OMA.R_Green68_green_68_variants_voloch_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green68.green_68.variants.voloch.R1.H2
-- END Green68.green_68.variants.voloch.R1

-- BEGIN Green68.green_68.variants.voloch.R2
section

/-!
A reduction along the envelope argument in Voloch, Arcs in projective planes
 over prime fields, J. Geometry 38 (1990), 198--200.
H1 isolates Segre's envelope construction and its exceptional components.
H2 is the point bound obtained from the quadratic Veronese embedding and
Stöhr--Voloch. The numerical elimination keeps the sharper constant 8/9.
The small configurations are handled by interpolation, without a hypothesis.
The monomial-index construction below extends @marcusbuffett's proof of
R1.H2, PR 6061. The interpolation and numerical elimination are proved here.
-/

namespace OMA.R_Green68_green_68_variants_voloch_R2
open Green68 MvPolynomial Module Submodule Finset
open scoped Classical

private lemma quad_dim (K : Type) [Field K] :
    Module.finrank K (restrictTotalDegree (Fin 2) K 2) = 6 := by
  classical
  let E := {s : Fin 2 →₀ ℕ // s.sum (fun _ e ↦ e) ≤ 2}
  let T := {v : Fin 3 × Fin 3 // v.1.val + v.2.val ≤ 2}
  have bound (s : E) : s.val 0 + s.val 1 ≤ 2 := by
    have h := s.property
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    exact h
  let f (s : E) : T := ⟨(⟨s.val 0, by have := bound s; omega⟩,
    ⟨s.val 1, by have := bound s; omega⟩), bound s⟩
  have inj : Function.Injective f := by
    intro x y he
    have h0 := congrArg (fun z : T ↦ z.val.1.val) he
    have h1 := congrArg (fun z : T ↦ z.val.2.val) he
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have surj : Function.Surjective f := by
    intro y
    let s : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![y.val.1.val, y.val.2.val]
    have hs : s.sum (fun _ e ↦ e) ≤ 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      exact y.property
    refine ⟨⟨s, hs⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> rfl
  let : Finite E := Finite.of_injective f inj
  let := Fintype.ofFinite E
  let basis : Basis E K (restrictTotalDegree (Fin 2) K 2) := basisRestrictSupport K _
  rw [Module.finrank_eq_card_basis basis]
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨inj, surj⟩)).trans (by decide)

private lemma conic_of_card_le_five (K : Type) [Field K]
    (A : Finset (Fin 2 → K)) (hA : A.card ≤ 5) :
    ∃ F : MvPolynomial (Fin 2) K, F ≠ 0 ∧ F.totalDegree ≤ 2 ∧
      ∀ a ∈ A, eval a F = 0 := by
  classical
  let U := restrictTotalDegree (Fin 2) K 2
  let ev : U →ₗ[K] (A → K) :=
    LinearMap.pi fun a : A => (aeval a.val).toLinearMap.comp U.subtype
  have hk : LinearMap.ker ev ≠ ⊥ := by
    intro hk
    have h := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hk)
    rw [show Module.finrank K U = 6 from quad_dim K] at h
    simp only [Module.finrank_pi, Fintype.card_coe] at h
    omega
  obtain ⟨u, hu, hn⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨u.val, fun h => hn (Subtype.ext h),
    (mem_restrictTotalDegree _ _ _).mp u.property, ?_⟩
  intro a ha
  exact congrFun hu ⟨a, ha⟩

/-- The geometric envelope step. The finite set Z lists each projective
point once, by normalizing its first nonzero coordinate to one. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ A : Finset (Fin 2 → ZMod p),
    MeetsLinesInAtMost 2 A → 6 ≤ A.card →
    (¬ ∃ Q : MvPolynomial (Fin 2) (ZMod p),
      Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧ ∀ a ∈ A, eval a Q = 0) →
    A.card ≤ p + 2 ∧
      (4 * A.card ≤ 3 * p + 5 ∨ A.card ≤ 4 * (p + 2 - A.card) ∨
        ∃ (n : ℕ) (F : MvPolynomial (Fin 3) (ZMod p)),
          3 ≤ n ∧ n ≤ 2 * (p + 2 - A.card) ∧ F.IsHomogeneous n ∧
          Irreducible (MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) F) ∧
          let Z := (univ : Finset (Fin 3 → ZMod p)).filter fun v =>
            (v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨
              (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)) ∧ eval v F = 0
          A.card * n ≤ 2 * Z.card)

/-- The plane-curve point bound coming from Stöhr--Voloch and the quadratic
Veronese embedding. It applies independently of any arc or its envelope. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (n : ℕ)
    (F : MvPolynomial (Fin 3) (ZMod p)),
    3 ≤ n → 2 * n ≤ p → F.IsHomogeneous n →
    Irreducible (MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) F) →
    let Z := (univ : Finset (Fin 3 → ZMod p)).filter fun v =>
      (v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨
        (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)) ∧ eval v F = 0
    5 * Z.card ≤ 10 * n * (n - 3) + 2 * n * (p + 5)
end OMA.R_Green68_green_68_variants_voloch_R2
end
-- STEP Green68.green_68.variants.voloch.R2.H1
example : OMA.R_Green68_green_68_variants_voloch_R2.H1 := by
  unfold OMA.R_Green68_green_68_variants_voloch_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green68.green_68.variants.voloch.R2.H1
-- STEP Green68.green_68.variants.voloch.R2.H2
example : OMA.R_Green68_green_68_variants_voloch_R2.H2 := by
  unfold OMA.R_Green68_green_68_variants_voloch_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green68.green_68.variants.voloch.R2.H2
-- END Green68.green_68.variants.voloch.R2

-- ANC R Green69.green_69.variants.elekes_szabo.R1
section

-- Reduction Green69.green_69.variants.elekes_szabo.R1 of the Elekes–Szabó conjecture.
-- Credit: @chris01-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The Elekes–Szabó conjecture: a set of n points with at least c n^2 triple lines has ten points
on a cubic, for n large. It is open (Green, 100 open problems, Problem 69; Elekes and Szabó,
arXiv:1302.5777, Conjecture 2.1). This file proves every degenerate case and splits what is left
along the line drawn in the literature: point sets on a curve of bounded degree, which is a
theorem of Elekes and Szabó, and point sets with no dense part on such a curve, which is open.

Proved here, inside main:
* If four points of A are collinear, ten points of A lie on three lines (two further triple
  lines avoiding the points already chosen exist by counting), hence on a cubic.
* If seven points of A lie on a conic, the conic and one further triple line carry ten points.
* If nine points of A carry two linearly independent cubics (for example a three by three grid
  of six triple lines, or any nine points that are the intersection of two cubics), then with
  any tenth point of A they lie on a cubic of the pencil.
* Cleaning: A has a subset B that keeps c n^2 / 2 triple lines and in which every point lies
  on at least c n / 2 triple lines of B (maximise the number of triple lines minus c n / 2
  times the number of points).

In the remaining case the ten points have to lie on an irreducible cubic.

H1 is the conjecture for point sets lying on an algebraic curve of degree at most d, with no
four points collinear. For an irreducible curve this is Theorem 2.2 of Elekes and Szabó; a
curve with several components should follow from their theorem on three curves (Theorem 4.1)
and the pigeonhole principle.
H2 is the conjecture for point sets in general position (no four collinear, no seven on a
conic, any nine points on a unique cubic) with every point on many triple lines, under the
further hypothesis that no subset with at least m points on a curve of degree at most d has
c' times its size squared triple lines. The solver chooses d and c' in terms of c; m is
arbitrary, and the threshold may depend on it.

The split loses nothing: the target implies both H1 and H2.
-/

namespace OMA.R_Green69_green_69_variants_elekes_szabo_R1

open scoped Finset
open Green69 MvPolynomial

/-- A nonzero polynomial of degree at most one vanishing on the line through two distinct points. -/
lemma exists_linear_form {x y : ℝ × ℝ} (hxy : x ≠ y) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 1 ∧
      ∀ z ∈ line[ℝ, x, y], eval ![z.1, z.2] F = 0 := by
  refine ⟨C (y.2 - x.2) * (X 0 - C x.1) - C (y.1 - x.1) * (X 1 - C x.2), ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (eval ![x.1 + 1, x.2]) h
    have h2 := congrArg (eval ![x.1, x.2 + 1]) h
    simp at h1 h2
    apply hxy
    ext <;> linarith
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_X _).le
      · simp
  · intro z hz
    rw [← vsub_vadd z x, vadd_left_mem_affineSpan_pair] at hz
    obtain ⟨r, hr⟩ := hz
    have h1 : r * (y.1 - x.1) = z.1 - x.1 := by simpa using congrArg Prod.fst hr
    have h2 : r * (y.2 - x.2) = z.2 - x.2 := by simpa using congrArg Prod.snd hr
    simp
    linear_combination (-(y.2 - x.2)) * h1 + (y.1 - x.1) * h2

/-- The line through two distinct points of a line is that line. -/
lemma line_eq_of_mem {x y p q : ℝ × ℝ} (hp : p ∈ line[ℝ, x, y]) (hq : q ∈ line[ℝ, x, y])
    (hpq : p ≠ q) : line[ℝ, p, q] = line[ℝ, x, y] := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s • (y - x) = p - x := by
    have := hp
    rw [← vsub_vadd p x, vadd_left_mem_affineSpan_pair] at this
    simpa using this
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t • (y - x) = q - x := by
    have := hq
    rw [← vsub_vadd q x, vadd_left_mem_affineSpan_pair] at this
    simpa using this
  have hst : t - s ≠ 0 := by
    intro h
    apply hpq
    have hst' : s = t := by linarith
    subst hst'
    exact sub_left_injective (hs.symm.trans ht)
  have hqp : q - p = (t - s) • (y - x) := by
    rw [sub_smul, hs, ht]; abel
  refine le_antisymm (affineSpan_pair_le_of_mem_of_mem hp hq)
    (affineSpan_pair_le_of_mem_of_mem ?_ ?_)
  · rw [← vsub_vadd x p, vadd_left_mem_affineSpan_pair]
    refine ⟨-s / (t - s), ?_⟩
    simp only [vsub_eq_sub]
    rw [hqp, smul_smul, div_mul_cancel₀ _ hst, neg_smul, hs]; abel
  · rw [← vsub_vadd y p, vadd_left_mem_affineSpan_pair]
    refine ⟨(1 - s) / (t - s), ?_⟩
    simp only [vsub_eq_sub]
    rw [hqp, smul_smul, div_mul_cancel₀ _ hst, sub_smul, one_smul, hs]; abel

/-- The set of triple lines is finite. -/
lemma tripleLines_finite (A : Finset (ℝ × ℝ)) : (tripleLines A).Finite := by
  classical
  refine Set.Finite.subset ((A ×ˢ A).image fun p : (ℝ × ℝ) × (ℝ × ℝ) => line[ℝ, p.1, p.2]).finite_toSet ?_
  rintro L ⟨x, hx, y, hy, z, -, -, -, -, -, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩)

/-- If there are more triple lines than `#T * #A`, some triple line misses `T`. -/
lemma exists_tripleLine_avoiding (A T : Finset (ℝ × ℝ))
    (h : #T * #A < (tripleLines A).ncard) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ z ∈ line[ℝ, x, y] ∧
      x ∉ T ∧ y ∉ T ∧ z ∉ T := by
  classical
  set bad : Finset (AffineSubspace ℝ (ℝ × ℝ)) :=
    (T ×ˢ A).image fun p : (ℝ × ℝ) × (ℝ × ℝ) => line[ℝ, p.1, p.2] with hbad
  have hcard : (bad : Set (AffineSubspace ℝ (ℝ × ℝ))).ncard < (tripleLines A).ncard := by
    rw [Set.ncard_coe_finset]
    refine lt_of_le_of_lt (Finset.card_image_le.trans ?_) h
    rw [Finset.card_product]
  obtain ⟨L, hL, hLbad⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hcard bad.finite_toSet
  obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzL, rfl⟩ := hL
  have key : ∀ p ∈ T, ∀ q ∈ A, line[ℝ, p, q] ≠ line[ℝ, x, y] := by
    intro p hp q hq he
    exact hLbad (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, he⟩))
  refine ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzL, ?_, ?_, ?_⟩
  · exact fun hxT => key x hxT y hy rfl
  · exact fun hyT => key y hyT x hx (line_eq_of_mem (right_mem_affineSpan_pair _ _ _)
      (left_mem_affineSpan_pair _ _ _) hxy.symm)
  · exact fun hzT => key z hzT x hx (line_eq_of_mem hzL (left_mem_affineSpan_pair _ _ _) hzx)

/-- Adding a triple line to a curve: three more points, one more degree. -/
lemma extend_by_line (A T : Finset (ℝ × ℝ)) (hTA : T ⊆ A) (d : ℕ)
    (h : #T * #A < (tripleLines A).ncard)
    (hT : ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ a ∈ T, eval ![a.1, a.2] F = 0) :
    ∃ T' ⊆ A, #T' = #T + 3 ∧ ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d + 1 ∧
      ∀ a ∈ T', eval ![a.1, a.2] F = 0 := by
  classical
  obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzL, hxT, hyT, hzT⟩ :=
    exists_tripleLine_avoiding A T h
  obtain ⟨F, hF0, hFd, hF⟩ := hT
  obtain ⟨G, hG0, hGd, hG⟩ := exists_linear_form hxy
  refine ⟨T ∪ {x, y, z}, ?_, ?_, F * G, mul_ne_zero hF0 hG0, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hTA ha
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_union_of_disjoint]
    · congr 1
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hzy.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hxy, hzx.symm⟩
    · rw [Finset.disjoint_right]
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add hFd hGd)
  · intro a ha
    rw [map_mul]
    rcases Finset.mem_union.1 ha with ha | ha
    · rw [hF a ha, zero_mul]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      have : a ∈ line[ℝ, x, y] := by
        rcases ha with rfl | rfl | rfl
        · exact left_mem_affineSpan_pair _ _ _
        · exact right_mem_affineSpan_pair _ _ _
        · exact hzL
      rw [hG a this, mul_zero]

/-- Four collinear points lie on a curve of degree one. -/
lemma linear_of_not_atMostOnLine {A : Finset (ℝ × ℝ)} (h : ¬ AtMostOnLine 3 A) :
    ∃ T ⊆ A, #T = 4 ∧ ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 1 ∧
      ∀ a ∈ T, eval ![a.1, a.2] F = 0 := by
  classical
  unfold AtMostOnLine at h
  push Not at h
  obtain ⟨S, hSA, hcol, hcard⟩ := h
  obtain ⟨T, hTS, hT4⟩ := Finset.exists_subset_card_eq (show 4 ≤ #S by omega)
  have hcolT : Collinear ℝ (T : Set (ℝ × ℝ)) := hcol.subset (Finset.coe_subset.2 hTS)
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < #T by omega)
  obtain ⟨F, hF0, hFd, hF⟩ := exists_linear_form hxy
  exact ⟨T, hTS.trans hSA, hT4, F, hF0, hFd, fun a ha =>
    hF a (hcolT.mem_affineSpan_of_mem_of_ne (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy)
      (Finset.mem_coe.2 ha) hxy)⟩

/-- Nine points carrying two independent cubics, plus any tenth point, lie on a cubic. -/
lemma ten_of_pencil (A T : Finset (ℝ × ℝ)) (hTA : T ⊆ A) (hT : #T = 9) (hA : 10 ≤ #A)
    (F G : MvPolynomial (Fin 2) ℝ) (hF : F.totalDegree ≤ 3) (hG : G.totalDegree ≤ 3)
    (hFT : ∀ a ∈ T, eval ![a.1, a.2] F = 0) (hGT : ∀ a ∈ T, eval ![a.1, a.2] G = 0)
    (hind : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → a • F + b • G ≠ 0) :
    ∃ S ⊆ A, #S = 10 ∧ OnCubic S := by
  classical
  obtain ⟨p, hpA, hpT⟩ : ∃ p ∈ A, p ∉ T := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (show A ⊆ T from hcon)
    omega
  refine ⟨insert p T, Finset.insert_subset hpA hTA, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hpT, hT]
  · by_cases hab : eval ![p.1, p.2] G ≠ 0 ∨ -eval ![p.1, p.2] F ≠ 0
    · refine ⟨eval ![p.1, p.2] G • F + (-eval ![p.1, p.2] F) • G, hind _ _ hab, ?_, ?_⟩
      · exact (totalDegree_add _ _).trans (max_le ((totalDegree_smul_le _ _).trans hF)
          ((totalDegree_smul_le _ _).trans hG))
      · intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · simp only [map_add, smul_eval]
          ring
        · simp only [map_add, smul_eval, hFT q hq, hGT q hq]
          ring
    · push Not at hab
      refine ⟨F, ?_, hF, ?_⟩
      · have := hind 1 0 (Or.inl one_ne_zero)
        simpa using this
      · intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · have := hab.2
          linarith
        · exact hFT q hq

/-- A crude bound on the number of triple lines. -/
lemma tripleLines_ncard_le (A : Finset (ℝ × ℝ)) : (tripleLines A).ncard ≤ #A * #A := by
  classical
  have hsub : tripleLines A ⊆
      ((A ×ˢ A).image fun p : (ℝ × ℝ) × (ℝ × ℝ) => line[ℝ, p.1, p.2] : Finset _) := by
    rintro L ⟨x, hx, y, hy, z, -, -, -, -, -, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩)
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (Finset.card_product _ _).le

/-- Cleaning: a subset that keeps half of the triple lines and in which every point lies on
many triple lines. -/
lemma exists_clean (A : Finset (ℝ × ℝ)) (c : ℝ) (hc : 0 < c)
    (h : c * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard) :
    ∃ B ⊆ A, c / 2 * (#A : ℝ) ^ 2 ≤ (tripleLines B).ncard ∧
      ∀ p ∈ B, c / 2 * (#A : ℝ) ≤
        ({L ∈ tripleLines B | p ∈ L} : Set (AffineSubspace ℝ (ℝ × ℝ))).ncard := by
  classical
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image A.powerset
    (fun B : Finset (ℝ × ℝ) => ((tripleLines B).ncard : ℝ) - c / 2 * (#A : ℝ) * #B)
    ⟨A, Finset.mem_powerset_self A⟩
  have hBA := Finset.mem_powerset.1 hB
  refine ⟨B, hBA, ?_, ?_⟩
  · have h1 := hmax A (Finset.mem_powerset_self A)
    have h2 : (0 : ℝ) ≤ c / 2 * (#A : ℝ) * #B := by positivity
    nlinarith
  · intro p hp
    have h1 := hmax (B.erase p) (Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hBA))
    have hsub : tripleLines B ⊆ tripleLines (B.erase p) ∪ {L ∈ tripleLines B | p ∈ L} := by
      intro L hL
      by_cases hpL : p ∈ L
      · exact Or.inr ⟨hL, hpL⟩
      · left
        obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzL, rfl⟩ := hL
        refine ⟨x, Finset.mem_erase.2 ⟨?_, hx⟩, y, Finset.mem_erase.2 ⟨?_, hy⟩,
          z, Finset.mem_erase.2 ⟨?_, hz⟩, hxy, hzx, hzy, hzL, rfl⟩
        · rintro rfl
          exact hpL (left_mem_affineSpan_pair _ _ _)
        · rintro rfl
          exact hpL (right_mem_affineSpan_pair _ _ _)
        · rintro rfl
          exact hpL hzL
    have hfin : (tripleLines (B.erase p) ∪ {L ∈ tripleLines B | p ∈ L}).Finite :=
      (tripleLines_finite _).union ((tripleLines_finite B).subset (Set.sep_subset _ _))
    have hcard : (tripleLines B).ncard ≤ (tripleLines (B.erase p)).ncard +
        ({L ∈ tripleLines B | p ∈ L} : Set (AffineSubspace ℝ (ℝ × ℝ))).ncard :=
      (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)
    have hcard' : ((tripleLines B).ncard : ℝ) ≤ (tripleLines (B.erase p)).ncard +
        (({L ∈ tripleLines B | p ∈ L} : Set (AffineSubspace ℝ (ℝ × ℝ))).ncard : ℝ) := by
      exact_mod_cast hcard
    have he : (#(B.erase p) : ℝ) + 1 = #B := by
      exact_mod_cast Finset.card_erase_add_one hp
    nlinarith

-- The conjecture for point sets on an algebraic curve of bounded degree.
def H1 : Prop :=
  ∀ d : ℕ, ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ B : Finset (ℝ × ℝ), n₀ < #B →
    AtMostOnLine 3 B →
    (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] F = 0) →
    c * (#B : ℝ) ^ 2 ≤ (tripleLines B).ncard → ∃ S ⊆ B, #S = 10 ∧ OnCubic S

-- The conjecture for point sets in general position with no dense part on a curve.
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ d : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∀ m : ℕ, ∃ n₀ : ℕ,
    ∀ A : Finset (ℝ × ℝ), n₀ < #A →
    AtMostOnLine 3 A →
    (∀ T ⊆ A, #T = 7 → ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 2 →
      ∃ a ∈ T, MvPolynomial.eval ![a.1, a.2] F ≠ 0) →
    (∀ T ⊆ A, #T = 9 → ∀ F G : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 3 → G.totalDegree ≤ 3 →
      (∀ a ∈ T, MvPolynomial.eval ![a.1, a.2] F = 0) →
      (∀ a ∈ T, MvPolynomial.eval ![a.1, a.2] G = 0) →
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • F + b • G = 0) →
    (∀ B ⊆ A, m ≤ #B →
      (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] F = 0) →
      ((tripleLines B).ncard : ℝ) < c' * (#B : ℝ) ^ 2) →
    c * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard →
    (∀ p ∈ A, c * (#A : ℝ) ≤
      ({L ∈ tripleLines A | p ∈ L} : Set (AffineSubspace ℝ (ℝ × ℝ))).ncard) →
    ∃ S ⊆ A, #S = 10 ∧ OnCubic S
end OMA.R_Green69_green_69_variants_elekes_szabo_R1
end

-- BEGIN Green69.green_69.variants.elekes_szabo.R1.H2.R1
section

-- Reduction Green69.green_69.variants.elekes_szabo.R1.H2.R1 of step Green69.green_69.variants.elekes_szabo.R1.H2
-- Credit: @chris01-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
The step is the Elekes–Szabó conjecture for point sets in general position. This file splits
it by the density c of triple lines, at c = 4/25. A set of n points with no four collinear has
at most n (n - 1) / 6 triple lines, so only 0 < c < 1/6 matters.

H1 is the dense range: n points, no four collinear, at least 4 n^2 / 25 triple lines. It is
true, by the following argument, which needs Euler's formula for line arrangements and so is
left as a step. Pass to the dual arrangement of n lines in the real projective plane, with t2
double points and t3 triple points, t2 + 3 t3 = n (n - 1) / 2. Euler's formula gives
1 + t2 + 2 t3 faces and shows that the sum over the faces of (number of sides - 3) is t2 - 3
(this is the proof of Melchior's inequality). Call a triple point good if its six faces are
triangles and its six neighbours along its three lines are triple points. A triple point on a
face with at least four sides is not good, and there are at most 4 (t2 - 3) of these; one next
to a double point is not good, and there are at most 4 t2 of these. So if t3 >= 8 t2, that is
if 25 t3 >= 4 n (n - 1), there is a good triple point. Its six neighbours and the nine lines
through them are, back in the plane, nine points and six triple lines forming a three by
three grid. The grid lies on two different cubics (three rows, three columns), so with any
tenth point it lies on a cubic of the pencil. This is the local step of Green and Tao, On
sets defining few ordinary lines, used there when t2 = O(n).

H2 is the range 0 < c < 4/25 of the step, unchanged otherwise. It is open. Below this
density no local argument is known: three by three grids are not forced in abstract linear
triple systems of positive density (Gishboliner and Shapira), and Solymosi's theorem that
they are forced for mutually avoiding sets (arXiv:2206.00889) uses an ordering that general
sets do not have.

The split loses nothing: the step implies H2, and H1 is a theorem.
-/

namespace OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R1

open scoped Finset
open Green69

-- Dense range: at least 4 n^2 / 25 triple lines and no four collinear points.
def H1 : Prop :=
  ∃ n₀ : ℕ, ∀ A : Finset (ℝ × ℝ), n₀ < #A → AtMostOnLine 3 A →
    4 / 25 * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard → ∃ S ⊆ A, #S = 10 ∧ OnCubic S

-- The general position case for densities below 4/25.
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < 4 / 25 → ∃ d : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∀ m : ℕ, ∃ n₀ : ℕ,
    ∀ A : Finset (ℝ × ℝ), n₀ < #A →
    AtMostOnLine 3 A →
    (∀ T ⊆ A, #T = 7 → ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 2 →
      ∃ a ∈ T, MvPolynomial.eval ![a.1, a.2] F ≠ 0) →
    (∀ T ⊆ A, #T = 9 → ∀ F G : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 3 → G.totalDegree ≤ 3 →
      (∀ a ∈ T, MvPolynomial.eval ![a.1, a.2] F = 0) →
      (∀ a ∈ T, MvPolynomial.eval ![a.1, a.2] G = 0) →
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • F + b • G = 0) →
    (∀ B ⊆ A, m ≤ #B →
      (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] F = 0) →
      ((tripleLines B).ncard : ℝ) < c' * (#B : ℝ) ^ 2) →
    c * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard →
    (∀ p ∈ A, c * (#A : ℝ) ≤
      ({L ∈ tripleLines A | p ∈ L} : Set (AffineSubspace ℝ (ℝ × ℝ))).ncard) →
    ∃ S ⊆ A, #S = 10 ∧ OnCubic S
end OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R1
end
-- STEP Green69.green_69.variants.elekes_szabo.R1.H2.R1.H1
example : OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R1.H1 := by
  unfold OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green69.green_69.variants.elekes_szabo.R1.H2.R1.H1
-- END Green69.green_69.variants.elekes_szabo.R1.H2.R1

-- BEGIN Green70.green_70.R1
section

-- Reduction Green70.green_70.R1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Green70_green_70_R1

def H1 : Prop := ∀ k : ℕ, ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ),
  n₀ ≤ P.card → Green70.HasCollinear k P ∨ Green70.HasMutuallyVisible 5 P

def H2 : Prop := ∀ k ℓ : ℕ, ℓ ≠ 5 → ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ),
  n₀ ≤ P.card → Green70.HasCollinear k P ∨ Green70.HasMutuallyVisible ℓ P
end OMA.R_Green70_green_70_R1
end
-- STEP Green70.green_70.R1.H1
example : OMA.R_Green70_green_70_R1.H1 := by
  unfold OMA.R_Green70_green_70_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green70.green_70.R1.H1
-- END Green70.green_70.R1

-- BEGIN Green70.green_70.variants.empty_pentagon.R1
section

/-!
Theorem 1 and the convex-layer argument of Abel et al.
Every large point set contains many collinear points or an empty pentagon.
arXiv:0904.0262
-/

namespace OMA.R_Green70_green_70_variants_empty_pentagon_R1

open Green70

/-- The Erdős–Szekeres theorem for possibly collinear planar sets. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
    ∃ S : Finset (ℝ × ℝ), S ⊆ P ∧ m ≤ S.card ∧
      (S : Set (ℝ × ℝ)) ⊆ frontier (convexHull ℝ (S : Set (ℝ × ℝ)))

/-- The convex-layer bound for sets with neither a long line nor an empty pentagon. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ m : ℕ, ∀ P S : Finset (ℝ × ℝ), S ⊆ P →
    (S : Set (ℝ × ℝ)) ⊆ frontier (convexHull ℝ (S : Set (ℝ × ℝ))) →
    ¬ HasCollinear k P → ¬ HasEmptyPentagon P → S.card < m
end OMA.R_Green70_green_70_variants_empty_pentagon_R1
end
-- STEP Green70.green_70.variants.empty_pentagon.R1.H1
example : OMA.R_Green70_green_70_variants_empty_pentagon_R1.H1 := by
  unfold OMA.R_Green70_green_70_variants_empty_pentagon_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green70.green_70.variants.empty_pentagon.R1.H1
-- STEP Green70.green_70.variants.empty_pentagon.R1.H2
example : OMA.R_Green70_green_70_variants_empty_pentagon_R1.H2 := by
  unfold OMA.R_Green70_green_70_variants_empty_pentagon_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green70.green_70.variants.empty_pentagon.R1.H2
-- END Green70.green_70.variants.empty_pentagon.R1

-- BEGIN Green70.green_70.variants.five_visible.R1
section

/-!
# Reduction R1 of Green70.green_70.variants.five_visible

The case ℓ = 5 of the big-line-big-clique question follows from the empty-pentagon
theorem (H1) together with the trivial small-k case (H2).
-/

open scoped Finset

namespace OMA.R_Green70_green_70_variants_five_visible_R1

/-- Generalised empty pentagon theorem [ABBCDHKLPW11, Theorem 3]: for every k ≥ 2, every
sufficiently large finite planar set contains k collinear points or an empty pentagon. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ),
    n₀ ≤ #P → Green70.HasCollinear k P ∨ Green70.HasEmptyPentagon P

/-- The case k = 1: any nonempty point set has a collinear singleton. -/
def H2 : Prop := ∀ P : Finset (ℝ × ℝ), 1 ≤ #P → Green70.HasCollinear 1 P
end OMA.R_Green70_green_70_variants_five_visible_R1
end
-- STEP Green70.green_70.variants.five_visible.R1.H1
example : OMA.R_Green70_green_70_variants_five_visible_R1.H1 := by
  unfold OMA.R_Green70_green_70_variants_five_visible_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green70.green_70.variants.five_visible.R1.H1
-- STEP Green70.green_70.variants.five_visible.R1.H2
example : OMA.R_Green70_green_70_variants_five_visible_R1.H2 := by
  unfold OMA.R_Green70_green_70_variants_five_visible_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green70.green_70.variants.five_visible.R1.H2
-- END Green70.green_70.variants.five_visible.R1

-- BEGIN Green72.no_k_in_line_big.R1
section

-- Credit: @marcusbuffett
namespace OMA.R_Green72_no_k_in_line_big_R1
open Finset Green72

/-- The large-parameter grid packing theorem of Grebennikov and Kwan,
stated as integer line incidence bounds. -/
def H1 : Prop := ∀ (k N : ℕ), 10 ^ 37 < k → k ≤ N →
  ∃ s ⊆ (range N ×ˢ range N), s.card = (k - 1) * N ∧ (∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) → -(N : ℤ) < a → a < N → -(N : ℤ) < b → b < N →
    (s.filter (fun i ↦ a * i.1 + b * i.2 = c)).card ≤ k - 1)

/-- Bounded integer line tests certify avoidance of real collinear subsets. -/
def H2 : Prop := ∀ (k N : ℕ) (s : Finset (ℕ × ℕ)), 2 ≤ k →
  s ⊆ (range N ×ˢ range N) → (∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) → -(N : ℤ) < a → a < N → -(N : ℤ) < b → b < N →
    (s.filter (fun i ↦ a * i.1 + b * i.2 = c)).card ≤ k - 1) → AllowedSet k N s
end OMA.R_Green72_no_k_in_line_big_R1
end
-- STEP Green72.no_k_in_line_big.R1.H1
example : OMA.R_Green72_no_k_in_line_big_R1.H1 := by
  unfold OMA.R_Green72_no_k_in_line_big_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green72.no_k_in_line_big.R1.H1
-- STEP Green72.no_k_in_line_big.R1.H2
example : OMA.R_Green72_no_k_in_line_big_R1.H2 := by
  unfold OMA.R_Green72_no_k_in_line_big_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green72.no_k_in_line_big.R1.H2
-- END Green72.no_k_in_line_big.R1

-- BEGIN Green75.green_75.R1
section

-- Reduction Green75.green_75.R1
-- Credit: @marcusbuffett

/-!
# Green 75 (Kupitz-Perles): the general-position case

A classical case of the problem: when no three points of `X` are collinear, there is a line
through two points of `X` with imbalance at most `1` (take the lexicographically lowest point `p`;
the other points are totally ordered by angle around `p`, and the line from `p` to the median
point halves the rest). This is `H1`. The open core `H2` is the problem for configurations that
contain three collinear points; Alon's examples, where every line through two points has
imbalance at least `2`, necessarily lie there.
-/

namespace OMA.R_Green75_green_75_R1
open Green75 Finset

/-- General position case, with the sharp constant `1`: if no three points of `X` lie on a
common line (`cross p q x ≠ 0` for distinct `p, q, x`), some line through two points of `X` has
the numbers of points on its two sides differing by at most `1`. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), 2 ≤ #X →
    (∀ p ∈ X, ∀ q ∈ X, ∀ x ∈ X, p ≠ q → x ≠ p → x ≠ q → cross p q x ≠ 0) →
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ imbalance X p q ≤ 1

/-- The open core: configurations with three distinct collinear points. -/
def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), 2 ≤ #X →
    (∃ p ∈ X, ∃ q ∈ X, ∃ x ∈ X, p ≠ q ∧ x ≠ p ∧ x ≠ q ∧ cross p q x = 0) →
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ imbalance X p q ≤ 100
end OMA.R_Green75_green_75_R1
end
-- STEP Green75.green_75.R1.H1
example : OMA.R_Green75_green_75_R1.H1 := by
  unfold OMA.R_Green75_green_75_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green75.green_75.R1.H1
-- END Green75.green_75.R1

-- BEGIN Green75.green_75.variants.pinchasi.R1
section

-- Credit: @marcusbuffett
namespace OMA.R_Green75_green_75_variants_pinchasi_R1
open Green75 Finset
open scoped Classical

/-- A shear puts a finite configuration into distinct horizontal coordinates without
changing its oriented side counts. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), ∃ e : (ℝ × ℝ) ↪ (ℝ × ℝ),
    Set.InjOn Prod.fst (↑(X.map e) : Set (ℝ × ℝ)) ∧
    ∀ p q, imbalance (X.map e) (e p) (e q) = imbalance X p q

/-- Pinchasi's crossing-level bound for finite arrangements of lines with distinct slopes.
The line indexed by (a,b) has height b − at. Concurrent lines count on neither side. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ A : Finset (ℝ × ℝ), 3 ≤ A.card →
    Set.InjOn Prod.fst (↑A : Set (ℝ × ℝ)) →
    ∃ p ∈ A, ∃ q ∈ A, p.1 < q.1 ∧ ∃ t : ℝ, q.2 - t*q.1 = p.2 - t*p.1 ∧
      ((|((A.filter fun x ↦ p.2 - t*p.1 < x.2 - t*x.1).card : ℤ) -
        ((A.filter fun x ↦ x.2 - t*x.1 < p.2 - t*p.1).card : ℤ)| : ℤ) : ℝ)
          ≤ C * Real.log (Real.log A.card)
end OMA.R_Green75_green_75_variants_pinchasi_R1
end
-- STEP Green75.green_75.variants.pinchasi.R1.H1
example : OMA.R_Green75_green_75_variants_pinchasi_R1.H1 := by
  unfold OMA.R_Green75_green_75_variants_pinchasi_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green75.green_75.variants.pinchasi.R1.H1
-- STEP Green75.green_75.variants.pinchasi.R1.H2
example : OMA.R_Green75_green_75_variants_pinchasi_R1.H2 := by
  unfold OMA.R_Green75_green_75_variants_pinchasi_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green75.green_75.variants.pinchasi.R1.H2
-- END Green75.green_75.variants.pinchasi.R1

-- BEGIN Green76.green_76.variants.exists_constant.R1
section

-- Reduction Green76.green_76.variants.exists_constant.R1 of Green's Problem 76 with a constant threshold
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Green 76 with a constant: any ratio below one is enough

The target asks for a constant `k` such that every finite set `A` of points in the plane has a set
`A'` of at most `|A| / 2` points that meets every closed axis-parallel rectangle containing at
least `k` points of `A` (Pach and Tardos, 2nd Emlektabla Workshop (2011), Problem 5; Green,
100 open problems, Problem 76).

* `H1` (the open core, a weaker form of the target): the same with `|A| / 2` replaced by `c |A|`
  for some constant `c < 1`. The target gives `H1` with `c = 1 / 2`, so `H1` is no stronger than
  the target; with `main` the two are equivalent.
* `H2` (elementary): if `B` meets every rectangle with at least `K` points of `A`, then every
  rectangle with at least `4 ^ r (K + 1)` points of `A` contains at least `r + 1` points of `B`.
  Proof: induction on `r`. Take a point `q` of `B` in the rectangle. The other points of `A` in
  the rectangle lie left of `q`, right of `q`, straight above `q` or straight below `q`, and each
  of these four parts lies in a closed subrectangle that misses `q`. One part has at least
  `4 ^ (r - 1) (K + 1)` points, so its subrectangle holds `r` points of `B`, none of them `q`.

`main` iterates `H1`: apply it to `A`, then to the set just found, and so on. After `j` rounds the
set has at most `c ^ j |A|` points, and by `H2` it still meets every rectangle that contains
enough points of `A` (the threshold grows with `j`, but `j` depends only on `c`). Take `j` with
`c ^ j ≤ 1 / 2`.

The sets `A'` are not required to be subsets of `A`. With that requirement the same iteration
works and the statement is false for every `c < 1`, by Pach and Tardos, Tight lower bounds for
the size of epsilon-nets, J. Amer. Math. Soc. 26 (2013).
-/

namespace OMA.R_Green76_green_76_variants_exists_constant_R1

open scoped Finset

/-- The open core: a constant threshold with `|A'| ≤ c |A|` for some constant `c < 1`. -/
def H1 : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∃ k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A' : Finset (ℝ × ℝ),
    (#A' : ℝ) ≤ c * #A ∧ Green76.HitsRichRectangles k A A'

/-- Elementary: a rectangle with `4 ^ r (K + 1)` points of `A` holds `r + 1` points of `B`. -/
def H2 : Prop :=
  ∀ (K : ℕ) (A B : Finset (ℝ × ℝ)), Green76.HitsRichRectangles K A B →
    ∀ (r : ℕ) (a b : ℝ × ℝ), 4 ^ r * (K + 1) ≤ #{p ∈ A | p ∈ Set.Icc a b} →
      r + 1 ≤ #{p ∈ B | p ∈ Set.Icc a b}

/-- Iterating `H1`: after `j` rounds the ratio is `c ^ j`, with some constant threshold. -/
lemma iterate (c : ℝ) (k : ℕ)
    (hk : ∀ A : Finset (ℝ × ℝ), ∃ A' : Finset (ℝ × ℝ),
      (#A' : ℝ) ≤ c * #A ∧ Green76.HitsRichRectangles k A A')
    (h2 : H2) (j : ℕ) :
    ∃ K : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A' : Finset (ℝ × ℝ),
      (#A' : ℝ) ≤ (max c 0) ^ j * #A ∧ Green76.HitsRichRectangles K A A' := by
  induction j with
  | zero =>
    exact ⟨1, fun A => ⟨A, by simp, Green76.hitsRichRectangles_self one_pos A⟩⟩
  | succ j ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨4 ^ k * (K + 1), fun A => ?_⟩
    obtain ⟨B, hB, hBhit⟩ := hK A
    obtain ⟨B', hB', hB'hit⟩ := hk B
    refine ⟨B', ?_, ?_⟩
    · have h1 : (#B' : ℝ) ≤ max c 0 * #B :=
        hB'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      calc (#B' : ℝ) ≤ max c 0 * #B := h1
        _ ≤ max c 0 * ((max c 0) ^ j * #A) := mul_le_mul_of_nonneg_left hB (le_max_right _ _)
        _ = (max c 0) ^ (j + 1) * #A := by ring
    · intro a b hab
      have h3 := h2 K A B hBhit k a b hab
      exact hB'hit a b (by omega)
end OMA.R_Green76_green_76_variants_exists_constant_R1
end
-- STEP Green76.green_76.variants.exists_constant.R1.H2
example : OMA.R_Green76_green_76_variants_exists_constant_R1.H2 := by
  unfold OMA.R_Green76_green_76_variants_exists_constant_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green76.green_76.variants.exists_constant.R1.H2
-- END Green76.green_76.variants.exists_constant.R1

-- BEGIN Green86.green_86.R1
section

-- Reduction Green86.green_86.R1
-- Credit: @marcusbuffett

/-!
# Green 86 (Komlós–Ruzsa): the range `c > 1/2`

A classical case: for every `c > 1/2` and all large `n`, some dilation `θ` puts at most `n^c` of
the points `θ a mod 1` into every interval of length `1/n`. Second moment over the dilations
`θ = j/P` (`P` a prime above every difference of `A`): each nonzero difference is within `1/n`
of an integer for at most `2(P/n + 1)` values of `j`, so some `j` has at most `4n` close ordered
pairs, while `m` points in one interval give `m(m-1)` close pairs; hence `m ≤ 1 + 2√n`. This is
`H1`. The open core `H2` is the range `0 < c ≤ 1/2` (Komlós, Ruzsa and Szemerédi reached
`c > 1/3`).
-/

namespace OMA.R_Green86_green_86_R1
open Green86

/-- The range `c > 1/2`, given by the second-moment argument over the dilations `j/P`. -/
def H1 : Prop :=
  ∀ c : ℝ, 1 / 2 < c → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ A.card →
    ∃ θ : ℝ, ∀ t : ℝ, (numInInterval A θ t : ℝ) ≤ (A.card : ℝ) ^ c

/-- The open core: the range `0 < c ≤ 1/2`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 / 2 → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ A.card →
    ∃ θ : ℝ, ∀ t : ℝ, (numInInterval A θ t : ℝ) ≤ (A.card : ℝ) ^ c
end OMA.R_Green86_green_86_R1
end
-- STEP Green86.green_86.R1.H1
example : OMA.R_Green86_green_86_R1.H1 := by
  unfold OMA.R_Green86_green_86_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green86.green_86.R1.H1
-- END Green86.green_86.R1

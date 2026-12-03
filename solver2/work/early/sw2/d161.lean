import Mathlib
import FormalConjectures.Wikipedia.TarskiExponentialFunctionProblem
import FormalConjectures.Wikipedia.TotalColoringConjecture
import FormalConjectures.Wikipedia.Transcendental
import FormalConjectures.Wikipedia.TuzaConjecture
import FormalConjectures.Wikipedia.UnionClosed
set_option maxHeartbeats 40000

-- BEGIN TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField.R1
section

-- Reduction TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField.R1 of Tarski's decidability theorem
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Decidability of the real ordered field from completeness of real closed fields

Following A. Tarski, *A decision method for elementary algebra and geometry* (1951), in the
form found in textbooks (e.g. D. Marker, *Model Theory: An Introduction*, Corollary 3.3.16 and
Lemma 2.2.8). Let `rcf` be the usual axiom system of real closed ordered fields in the language
`(+, *, -, 0, 1, ≤)`: the field axioms, the axioms of a linear order, compatibility of `≤` with
`+` and `*`, existence of square roots of nonnegative elements, and a root for every monic
polynomial of odd degree. The project format allows no auxiliary definitions, so the explicit
set `rcf` is written out, identically, inside `H1`, `H3` and `H4`. It is built from concrete terms
only (no choice), so that `H3` is a genuine computability statement.

* `H1` (Tarski, the deep input): the theory `rcf` is complete. This is the consequence of
  Tarski–Seidenberg quantifier elimination for real closed fields.
* `H2` (a complete theory with a recursive set of axioms is decidable; this is the
  effective form of Gödel's completeness theorem, stated here for the language of ordered
  rings only).
* `H3` (elementary computability): the set of axioms `rcf` is recursive.
* `H4` (elementary): the real numbers are a model of `rcf`.

`main`: by `H1` and `H4` a sentence holds in `ℝ` iff it is a consequence of `rcf`, so the complete
theory of `ℝ` and `rcf` have the same consequences, and `rcf` is decidable by `H2` and `H3`.
-/

namespace OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_real_orderedField_R1

open FirstOrder FirstOrder.Language

/-- Tarski: the theory `rcf` of real closed ordered fields is complete. The axioms are: the field
axioms; the axioms of a linear order; `x ≤ y → x + z ≤ y + z`; `0 ≤ x → 0 ≤ y → 0 ≤ x * y`;
`0 ≤ x → ∃ y, y * y = x`; and for every odd `n = 2k + 1` the sentence
`∀ a₀ … aₙ₋₁, ∃ x, a₀ + x (a₁ + x (⋯ + x (aₙ₋₁ + x * 1))) = 0`
(every monic polynomial of odd degree has a root, written in Horner form). -/
def H1 : Prop :=
  let r := fun (n : ℕ) (t : Language.ring.Term (Empty ⊕ Fin n)) =>
    (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onTerm t
  let rcf : (Language.ring.sum Language.order).Theory :=
    (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onTheory Theory.field ∪
    (Language.ring.sum Language.order).linearOrderTheory ∪
    {∀' ∀' ∀' ((r 3 (&0)).le (r 3 (&1)) ⟹ (r 3 (&0 + &2)).le (r 3 (&1 + &2))),
     ∀' ∀' ((r 2 0).le (r 2 (&0)) ⟹ ((r 2 0).le (r 2 (&1)) ⟹ (r 2 0).le (r 2 (&0 * &1)))),
     ∀' ((r 1 0).le (r 1 (&0)) ⟹ ∃' ((r 2 (&1 * &1)) =' (r 2 (&0))))} ∪
    Set.range fun k : ℕ => (BoundedFormula.alls (∃' ((r (2 * k + 1 + 1)
      ((List.finRange (2 * k + 1)).foldr (fun i t => Term.var (Sum.inr i.castSucc) +
        Term.var (Sum.inr (Fin.last (2 * k + 1))) * t) 1)) =' (r (2 * k + 1 + 1) 0))) :
      (Language.ring.sum Language.order).Sentence)
  rcf.IsComplete

/-- A complete theory with a recursive set of axioms is decidable (language of ordered rings). -/
def H2 : Prop :=
  ∀ T : (Language.ring.sum Language.order).Theory, T.IsRecursive → T.IsComplete → T.IsDecidable

/-- The axiom system `rcf` (the same set of sentences as in the first hypothesis) is a recursive
set of sentences. -/
def H3 : Prop :=
  let r := fun (n : ℕ) (t : Language.ring.Term (Empty ⊕ Fin n)) =>
    (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onTerm t
  let rcf : (Language.ring.sum Language.order).Theory :=
    (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onTheory Theory.field ∪
    (Language.ring.sum Language.order).linearOrderTheory ∪
    {∀' ∀' ∀' ((r 3 (&0)).le (r 3 (&1)) ⟹ (r 3 (&0 + &2)).le (r 3 (&1 + &2))),
     ∀' ∀' ((r 2 0).le (r 2 (&0)) ⟹ ((r 2 0).le (r 2 (&1)) ⟹ (r 2 0).le (r 2 (&0 * &1)))),
     ∀' ((r 1 0).le (r 1 (&0)) ⟹ ∃' ((r 2 (&1 * &1)) =' (r 2 (&0))))} ∪
    Set.range fun k : ℕ => (BoundedFormula.alls (∃' ((r (2 * k + 1 + 1)
      ((List.finRange (2 * k + 1)).foldr (fun i t => Term.var (Sum.inr i.castSucc) +
        Term.var (Sum.inr (Fin.last (2 * k + 1))) * t) 1)) =' (r (2 * k + 1 + 1) 0))) :
      (Language.ring.sum Language.order).Sentence)
  rcf.IsRecursive

/-- The real numbers are a model of `rcf` (the same set of sentences as in the first
hypothesis): they form a real closed ordered field. -/
def H4 : Prop :=
  let r := fun (n : ℕ) (t : Language.ring.Term (Empty ⊕ Fin n)) =>
    (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onTerm t
  let rcf : (Language.ring.sum Language.order).Theory :=
    (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onTheory Theory.field ∪
    (Language.ring.sum Language.order).linearOrderTheory ∪
    {∀' ∀' ∀' ((r 3 (&0)).le (r 3 (&1)) ⟹ (r 3 (&0 + &2)).le (r 3 (&1 + &2))),
     ∀' ∀' ((r 2 0).le (r 2 (&0)) ⟹ ((r 2 0).le (r 2 (&1)) ⟹ (r 2 0).le (r 2 (&0 * &1)))),
     ∀' ((r 1 0).le (r 1 (&0)) ⟹ ∃' ((r 2 (&1 * &1)) =' (r 2 (&0))))} ∪
    Set.range fun k : ℕ => (BoundedFormula.alls (∃' ((r (2 * k + 1 + 1)
      ((List.finRange (2 * k + 1)).foldr (fun i t => Term.var (Sum.inr i.castSucc) +
        Term.var (Sum.inr (Fin.last (2 * k + 1))) * t) 1)) =' (r (2 * k + 1 + 1) 0))) :
      (Language.ring.sum Language.order).Sentence)
  (ℝ : Type) ⊨ rcf

/-- A decidable complete theory true in `ℝ` has the same consequences as the complete theory of
`ℝ`, which is therefore decidable. -/
lemma key (T : (Language.ring.sum Language.order).Theory) (hc : T.IsComplete)
    (hd : T.IsDecidable) (hR : (ℝ : Type) ⊨ T) :
    ((Language.ring.sum Language.order).completeTheory ℝ).IsDecidable := by
  refine (Theory.isDecidable_congr fun φ => ?_).2 hd
  constructor
  · intro h
    have hφ : (ℝ : Type) ⊨ φ := h.realize_sentence ℝ
    rcases hc.2 φ with h' | h'
    · exact h'
    · exact absurd hφ (by simpa using h'.realize_sentence ℝ)
  · intro h
    exact Theory.models_sentence_of_mem (mem_completeTheory.2 (h.realize_sentence ℝ))
end OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_real_orderedField_R1
end
-- STEP TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField.R1.H2
example : OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_real_orderedField_R1.H2 := by
  unfold OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_real_orderedField_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField.R1.H2
-- STEP TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField.R1.H3
example : OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_real_orderedField_R1.H3 := by
  unfold OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_real_orderedField_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField.R1.H3
-- STEP TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField.R1.H4
example : OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_real_orderedField_R1.H4 := by
  unfold OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_real_orderedField_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField.R1.H4
-- END TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField.R1

-- BEGIN TotalColoringConjecture.total_coloring_conjecture.R1
section

/-!
# Reduction R1 of the total colouring conjecture
Credit: @sntntHb

Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

Split by the maximum degree of the graph:
* H1: maximum degree at most 1 (elementary: explicit colourings with 2 or 3 colours).
* H2: maximum degree between 2 and 5 (known: Rosenfeld and Vijayaditya (1971) for degree 3,
  cycles and paths for degree 2, Kostochka (1996) for degrees 4 and 5; not in Mathlib).
* H3: maximum degree at least 6 (the open core of the conjecture).
No implication runs between the degree classes: putting a graph next to a component of larger
degree raises the number of colours allowed, so the classes are independent cases.
-/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1

open SimpleGraph

/-- Graphs of maximum degree at most 1. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 1 → G.totalChromaticNumber ≤ G.maxDegree + 2

/-- Graphs of maximum degree 2 to 5 (Rosenfeld, Vijayaditya, Kostochka). -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ≤ G.maxDegree → G.maxDegree ≤ 5 → G.totalChromaticNumber ≤ G.maxDegree + 2

/-- Graphs of maximum degree at least 6 (open). -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ G.maxDegree → G.totalChromaticNumber ≤ G.maxDegree + 2
end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1
end
-- STEP TotalColoringConjecture.total_coloring_conjecture.R1.H1
example : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1.H1 := by
  unfold OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP TotalColoringConjecture.total_coloring_conjecture.R1.H1
-- END TotalColoringConjecture.total_coloring_conjecture.R1

-- BEGIN TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1
section

/-! Reduction of the total colouring conjecture for graphs of maximum degree at most 5 to
the Rosenfeld-Vijayaditya case (maximum degree 2 or 3) and Kostochka's theorem (maximum degree
4 or 5), handling the cases of maximum degree 0 and 1 directly by constructing explicit total
colourings with 2 and 3 colours respectively. -/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1

open SimpleGraph

private lemma adj_false_of_maxDegree_eq_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h0 : G.maxDegree = 0) {u v : V}
    (huv : G.Adj u v) : False := by
  have hdeg : G.degree u ≤ 0 := h0 ▸ G.degree_le_maxDegree u
  have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).2 huv
  have hpos : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨v, hmem⟩
  omega

private lemma totalChromaticNumber_le_two_of_maxDegree_eq_zero {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (h0 : G.maxDegree = 0) :
    G.totalChromaticNumber ≤ 2 := by
  refine Nat.sInf_le ⟨fun _ => (0 : Fin 2), ?_, ?_, ?_⟩
  · intro u v huv
    exact (adj_false_of_maxDegree_eq_zero G h0 huv).elim
  · intro e _ _ _
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      exact (adj_false_of_maxDegree_eq_zero G h0 (G.mem_edgeSet.1 he)).elim
  · intro _ e _
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      exact (adj_false_of_maxDegree_eq_zero G h0 (G.mem_edgeSet.1 he)).elim

private lemma adj_unique_of_maxDegree_le_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h1 : G.maxDegree ≤ 1) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) : v = w := by
  have hdeg : (G.neighborFinset u).card ≤ 1 := by
    rw [G.card_neighborFinset_eq_degree]
    exact le_trans (G.degree_le_maxDegree u) h1
  exact Finset.card_le_one.1 hdeg v ((G.mem_neighborFinset u v).2 huv)
    w ((G.mem_neighborFinset u w).2 huw)

private lemma totalChromaticNumber_le_three_of_maxDegree_le_one {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (h1 : G.maxDegree ≤ 1) :
    G.totalChromaticNumber ≤ 3 := by
  classical
  let e := Fintype.equivFin V
  let c : V ⊕ G.edgeSet → Fin 3 := fun x =>
    match x with
    | Sum.inl v => if ∃ w : V, G.Adj v w ∧ e v < e w then (0 : Fin 3) else (1 : Fin 3)
    | Sum.inr _ => (2 : Fin 3)
  refine Nat.sInf_le ⟨c, ?_, ?_, ?_⟩
  · intro u v huv
    simp only [c]
    have hne : e u ≠ e v := fun h => G.ne_of_adj huv (e.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hu : ∃ w : V, G.Adj u w ∧ e u < e w := ⟨v, huv, hlt⟩
      have hv : ¬ ∃ w : V, G.Adj v w ∧ e v < e w := by
        rintro ⟨w, hvw, hlt'⟩
        have hwu : w = u := adj_unique_of_maxDegree_le_one G h1 hvw huv.symm
        subst hwu
        exact lt_asymm hlt hlt'
      simp [hu, hv]
    · have hv : ∃ w : V, G.Adj v w ∧ e v < e w := ⟨u, huv.symm, hgt⟩
      have hu : ¬ ∃ w : V, G.Adj u w ∧ e u < e w := by
        rintro ⟨w, huw, hlt'⟩
        have hwv : w = v := adj_unique_of_maxDegree_le_one G h1 huw huv
        subst hwv
        exact lt_asymm hgt hlt'
      simp [hu, hv]
  · intro e1 e2 hne ⟨v, hv1, hv2⟩
    exfalso
    rcases e1 with ⟨s1, hs1⟩
    rcases e2 with ⟨s2, hs2⟩
    induction s1 using Sym2.ind with
    | _ u1 w1 =>
      induction s2 using Sym2.ind with
      | _ u2 w2 =>
        have hadj1 : G.Adj u1 w1 := G.mem_edgeSet.1 hs1
        have hadj2 : G.Adj u2 w2 := G.mem_edgeSet.1 hs2
        have h1' : v = u1 ∨ v = w1 := Sym2.mem_iff.1 hv1
        have h2' : v = u2 ∨ v = w2 := Sym2.mem_iff.1 hv2
        apply hne
        apply Subtype.ext
        rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
        · have := adj_unique_of_maxDegree_le_one G h1 hadj1 hadj2
          subst this; rfl
        · have := adj_unique_of_maxDegree_le_one G h1 hadj1 hadj2.symm
          subst this; exact Sym2.eq_swap
        · have := adj_unique_of_maxDegree_le_one G h1 hadj1.symm hadj2
          subst this; exact Sym2.eq_swap
        · have := adj_unique_of_maxDegree_le_one G h1 hadj1.symm hadj2.symm
          subst this; rfl
  · intro v _ _
    simp only [c]
    split_ifs <;> decide

/-- Rosenfeld-Vijayaditya (1971): every finite simple graph of maximum degree 2 or 3 has
total chromatic number at most `Δ + 2`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.maxDegree = 2 ∨ G.maxDegree = 3) → G.totalChromaticNumber ≤ G.maxDegree + 2

/-- Kostochka (1996): every finite simple graph of maximum degree 4 or 5 has
total chromatic number at most `Δ + 2`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.maxDegree = 4 ∨ G.maxDegree = 5) → G.totalChromaticNumber ≤ G.maxDegree + 2
end OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1
end
-- STEP TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H1
example : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1.H1 := by
  unfold OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H1
-- END TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1

-- BEGIN TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1
section

/-! Kostochka's total-coloring proof splits into the six-color theorem in Section 3,
the reduction to regular matched multigraphs in Section 6, and the seven-color
theorem for those multigraphs in Sections 4 and 5. The multiplicity of an edge
is a natural number. Each color set for an adjacent pair colors its parallel copies. -/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1_H2_R1
open SimpleGraph

/-- A finite simple graph of maximum degree four admits a six-total-coloring. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 4 → G.TotalColorable 6

/-- Any counterexample of maximum degree five yields a 5-regular loopless multigraph
whose support has a perfect matching and which also has no seven-total-coloring. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 5 → ¬ G.TotalColorable 7 →
    ∃ (W : Type) (_ : Fintype W) (A : SimpleGraph W) (mult : W → W → ℕ),
      (∀ x y, mult x y = mult y x) ∧ (∀ x, mult x x = 0) ∧
      (∀ x, ∑ y, mult x y = 5) ∧ (∀ x y, A.Adj x y ↔ 0 < mult x y) ∧
      (∃ M : A.Subgraph, M.IsPerfectMatching) ∧
      ¬ ∃ (vc : W → Fin 7) (ec : W → W → Finset (Fin 7)),
        (∀ x y, ec x y = ec y x) ∧ (∀ x y, (ec x y).card = mult x y) ∧
        (∀ x y, A.Adj x y → vc x ≠ vc y) ∧ (∀ x y, vc x ∉ ec x y) ∧
        (∀ x y z, y ≠ z → Disjoint (ec x y) (ec x z))

/-- Every 5-regular loopless multigraph whose support has a perfect matching
has a seven-total-coloring. Distinct parallel edges receive distinct colors. -/
def H3 : Prop :=
  ∀ (W : Type) [Fintype W] (A : SimpleGraph W) (mult : W → W → ℕ),
    (∀ x y, mult x y = mult y x) → (∀ x, mult x x = 0) →
    (∀ x, ∑ y, mult x y = 5) → (∀ x y, A.Adj x y ↔ 0 < mult x y) →
    (∃ M : A.Subgraph, M.IsPerfectMatching) →
    ∃ (vc : W → Fin 7) (ec : W → W → Finset (Fin 7)),
        (∀ x y, ec x y = ec y x) ∧ (∀ x y, (ec x y).card = mult x y) ∧
        (∀ x y, A.Adj x y → vc x ≠ vc y) ∧ (∀ x y, vc x ∉ ec x y) ∧
        (∀ x y z, y ≠ z → Disjoint (ec x y) (ec x z))
end OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1_H2_R1
end
-- STEP TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H1
example : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1_H2_R1.H1 := by
  unfold OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H1
-- STEP TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H2
example : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1_H2_R1.H2 := by
  unfold OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H2
-- END TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1

-- BEGIN TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R1
section

/-!
# Reduction of the Molloy-Reed total colouring bound

Reduction `TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R1`.

The target asks for an absolute constant `C` with `chi''(G) <= Delta(G) + C` for every finite
simple graph `G`. The reduction splits the degree range at an absolute threshold `Delta0`:

* `H1` is the Molloy-Reed (1998) theorem itself, restricted to the large-degree regime
  `Delta0 <= Delta(G)`: a probabilistic total colouring with an absolute additive constant `C1`.
  This is the whole mathematical content of the published result and the only part that is not
  elementary.
* `H2` is the universal greedy total colouring bound `chi''(G) <= 2 * Delta(G) + 1`, valid for
  every graph with no hypothesis on the degree. It follows from a greedy colouring of the total
  graph on `V (+) E(G)`, whose maximum degree is at most `2 * Delta(G)`.

`main` sets `C = max C1 (Delta0 + 1)` and splits on `Delta0 <= Delta(G)`:
in the large-degree regime `H1` gives `chi'' <= Delta + C1 <= Delta + C`; in the
bounded-degree regime `Delta(G) < Delta0` the greedy bound gives
`chi'' <= 2 * Delta + 1 <= Delta + (Delta0 + 1) <= Delta + C`.
Hence a single absolute constant works for all graphs, which is the target.
-/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1

/-- Molloy-Reed (1998) in the large-degree regime: above an absolute threshold `Delta0` the total
chromatic number exceeds the maximum degree by at most an absolute constant `C1`. -/
def H1 : Prop :=
  ∃ Delta0 C1 : Nat,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Delta0 ≤ G.maxDegree →
        G.totalChromaticNumber ≤ G.maxDegree + C1

/-- Universal greedy total colouring bound: the total graph on `V (+) E(G)` has maximum degree at
most `2 * Delta(G)`, so a greedy colouring uses at most `2 * Delta(G) + 1` colours. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.totalChromaticNumber ≤ 2 * G.maxDegree + 1
end OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1
end
-- STEP TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R1.H2
example : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1.H2 := by
  unfold OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R1.H2
-- END TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R1

-- BEGIN Transcendental.transcendental_eulerMascheroniConstant_or_gompertzConstant.R1
section

/-!
# Euler's constant and the exponential integral at minus one

Rivoal, Michigan Mathematical Journal 61 (2012), equation (2.2) and
Section 5(ii), reduces the assertion to the independence of two E-values.
The constant in this checkout is the negative of the usual positive
Gompertz constant. Consequently the series E(-1) is the formal Gompertz
constant times exp(-1), minus Euler's constant.

We identify the logarithmic integral on the positive half-line with the
Gamma derivative at one. Integration by parts identifies its tail with
the integral defining the formal constant. The analytic hypothesis only
concerns a convergent series on the unit interval. For the algebraic step
we extend scalars to the field of real algebraic numbers. If both
constants were algebraic, E(-1) would lie in the subalgebra generated
by exp(-1) over that field. Credit: @ZedingZhang.
-/

namespace OMA.R_Transcendental_transcendental_eulerMascheroniConstant_or_gompertzConstant_R1

open Filter Set Real MeasureTheory
open scoped Topology

private lemma log_moment :
    (∫ t : ℝ in Ioi 0, log t * exp (-t)) = -eulerMascheroniConstant := by
  have positive : Complex.Gamma =ᶠ[𝓝 (1:ℂ)] Complex.GammaIntegral := by
    have op : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [op.mem_nhds (show (1:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num)] with s hs
    exact Complex.Gamma_eq_integral hs
  have hd := (Complex.hasDerivAt_GammaIntegral (s := (1:ℂ)) (by norm_num)).congr_of_eventuallyEq positive
  have eqn := hd.unique Complex.hasDerivAt_Gamma_one
  apply Complex.ofReal_injective
  simpa only [sub_self, Complex.cpow_zero, one_mul, ← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.ofReal_neg] using eqn

private lemma tail_integral
    (integ : IntegrableOn (fun t : ℝ => log t * exp (-t)) (Ioi 1)) :
    (∫ t : ℝ in Ioi 1, log t * exp (-t)) = ∫ t : ℝ in Ioi 1, exp (-t)/t := by
  have tail : IntegrableOn (fun t : ℝ => exp (-t)/t) (Ioi 1) := by
    refine (integrableOn_exp_neg_Ioi 1).mono'
      ((Real.measurable_exp.comp measurable_neg).div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have h : (1:ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le (by linarith))]
    exact div_le_self (exp_pos _).le h.le
  have hu (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) : HasDerivAt log t⁻¹ t :=
    hasDerivAt_log (by have h : 1 < t := ht; linarith)
  have hv (t : ℝ) (_ht : t ∈ Ioi (1:ℝ)) :
      HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-t)) t := by
    simpa only [mul_neg_one] using (hasDerivAt_neg t).exp
  have atOne : Tendsto (fun t : ℝ => log t * exp (-t)) (𝓝[>] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => log t * exp (-t)) 1 := by fun_prop (disch := norm_num)
    have hh : Tendsto (fun t : ℝ => log t * exp (-t)) (𝓝[>] 1) (𝓝 (log 1 * exp (-1))) :=
      hc.continuousWithinAt (s := Ioi 1)
    simpa only [log_one, zero_mul] using hh
  have atInf : Tendsto (fun t : ℝ => log t * exp (-t)) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun t : ℝ => t * exp (-t))
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      exact mul_nonneg (log_nonneg ht) (exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      exact mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos (by linarith)).trans (by linarith))
        (exp_pos _).le
    · simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hleft : IntegrableOn (fun t : ℝ => log t * -exp (-t)) (Ioi 1) := by
    simpa only [Pi.neg_def, mul_neg] using integ.neg
  have hright : IntegrableOn (fun t : ℝ => t⁻¹ * exp (-t)) (Ioi 1) := by
    simpa only [div_eq_mul_inv, mul_comm] using tail
  have eqn := integral_Ioi_mul_deriv_eq_deriv_mul hu hv hleft hright atOne atInf
  have tailEq : (∫ t : ℝ in Ioi 1, log t * exp (-t)) =
      ∫ t : ℝ in Ioi 1, t⁻¹ * exp (-t) := by
    simpa only [mul_neg, integral_neg, sub_self, zero_sub, neg_inj] using eqn
  simpa only [div_eq_mul_inv, mul_comm] using tailEq

private lemma interval_relation :
    (∫ t : ℝ in Ioc 0 1, log t * exp (-t)) =
      gompertzConstant * exp (-1) - eulerMascheroniConstant := by
  have integ : IntegrableOn (fun t : ℝ => log t * exp (-t)) (Ioi 0) := by
    by_contra h
    have eqn := log_moment
    rw [integral_undef h] at eqn
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hi := integ.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1)
  have ht := integ.mono_set (Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num))
  have split := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi ht
  rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1), log_moment, tail_integral ht] at split
  have cancel : exp 1 * exp (-1) = 1 := by rw [← exp_add]; norm_num
  unfold gompertzConstant
  linarith [show (-(exp 1) * (∫ t : ℝ in Ioi 1, exp (-t)/t)) * exp (-1) =
      -(∫ t : ℝ in Ioi 1, exp (-t)/t) by
    calc
      _ = -(exp 1 * exp (-1)) * (∫ t : ℝ in Ioi 1, exp (-t)/t) := by ring
      _ = _ := by rw [cancel]; ring]

private lemma affine_obstruction {a g z y : ℝ}
    (ind : AlgebraicIndependent ℚ (fun b : Bool => if b then y else z))
    (affine : y = g*z-a) : Transcendental ℚ a ∨ Transcendental ℚ g := by
  classical
  by_cases ha : IsAlgebraic ℚ a
  · right
    intro hg
    let K := algebraicClosure ℚ ℝ
    let v (b : Bool) := if b then y else z
    let A := Algebra.adjoin K (v '' ({false} : Set Bool))
    have independent : AlgebraicIndependent K v := ind.algebraicClosure
    have trans := independent.transcendental_adjoin (s := ({false} : Set Bool))
      (i := true) (by simp)
    have az : z ∈ A := Algebra.subset_adjoin ⟨false, by simp, rfl⟩
    have aa : a ∈ A := A.algebraMap_mem (⟨a, mem_algebraicClosure_iff.mpr ha⟩ : K)
    have ag : g ∈ A := A.algebraMap_mem (⟨g, mem_algebraicClosure_iff.mpr hg⟩ : K)
    have ay : y ∈ A := by rw [affine]; exact A.sub_mem (A.mul_mem ag az) aa
    exact trans (isAlgebraic_algebraMap (⟨y,ay⟩ : A))
  · exact Or.inl ha

/-- The integrated exponential series at minus one. -/
def H1 : Prop :=
  HasSum (fun n : ℕ => (-1:ℝ)^(n+1) / (((n:ℝ)+1) * ((n+1).factorial:ℝ)))
    (∫ t : ℝ in Ioc 0 1, log t * exp (-t))

/-- Rivoal's E-function value and exp(-1) are algebraically independent. -/
def H2 : Prop :=
  let y : ℝ := ∑' n : ℕ, (-1:ℝ)^(n+1) / (((n:ℝ)+1) * ((n+1).factorial:ℝ))
  AlgebraicIndependent ℚ (fun b : Bool => if b then y else exp (-1))
end OMA.R_Transcendental_transcendental_eulerMascheroniConstant_or_gompertzConstant_R1
end
-- STEP Transcendental.transcendental_eulerMascheroniConstant_or_gompertzConstant.R1.H1
example : OMA.R_Transcendental_transcendental_eulerMascheroniConstant_or_gompertzConstant_R1.H1 := by
  unfold OMA.R_Transcendental_transcendental_eulerMascheroniConstant_or_gompertzConstant_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Transcendental.transcendental_eulerMascheroniConstant_or_gompertzConstant.R1.H1
-- END Transcendental.transcendental_eulerMascheroniConstant_or_gompertzConstant.R1

-- BEGIN TuzaConjecture.tuza_conjecture.R1
section

-- Reduction TuzaConjecture.tuza_conjecture.R1 of Tuza's conjecture: every finite graph satisfies
-- tau(G) ≤ 2 nu(G), where tau is the least number of edges meeting every triangle and nu the
-- largest number of pairwise edge-disjoint triangles.
-- Credit: @marcusbuffett
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- This is a classical slice, not progress on the conjecture itself. H1 is the case nu(G) ≤ 1:
-- a triangle-free graph needs no edge, and a graph whose triangles pairwise share an edge can be
-- covered by two edges (Tuza 1990). It also follows from the known general bound
-- tau ≤ (66/23) nu (Haxell 1999; the catalogue variant tuza_conjecture.variants.haxell, merged
-- upstream with the bound 165/59), because 66/23 < 3 and tau is an integer. That route gives
-- nothing for nu ≥ 2, so H2, the conjecture for graphs with at least two edge-disjoint
-- triangles, carries the whole open difficulty.

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1

open TuzaConjecture

/-- Tuza's conjecture for graphs with at most one edge-disjoint triangle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), trianglePackingNumber G ≤ 1 →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

/-- Tuza's conjecture for graphs with at least two edge-disjoint triangles. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 2 ≤ trianglePackingNumber G →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G
end OMA.R_TuzaConjecture_tuza_conjecture_R1
end
-- STEP TuzaConjecture.tuza_conjecture.R1.H1
example : OMA.R_TuzaConjecture_tuza_conjecture_R1.H1 := by
  unfold OMA.R_TuzaConjecture_tuza_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP TuzaConjecture.tuza_conjecture.R1.H1
-- END TuzaConjecture.tuza_conjecture.R1

-- ANC R TuzaConjecture.tuza_conjecture.R1.H2.R1
section

-- Reduction TuzaConjecture.tuza_conjecture.R1.H2.R1 of step TuzaConjecture.tuza_conjecture.R1.H2
-- Credit: @UrielSC26

/-! Target: Tuza's bound `τ(G) ≤ 2 ν(G)` for graphs with `ν(G) ≥ 2`.

`H1` is the bound for `ν(G) ≤ 2`, a finite case analysis (proved in the step file).
`H2` is the bound for graphs with `ν(G) ≥ 3` that have no reducible triangle. A triangle `T` is
reducible when two edges `e`, `f` of `G` meet every triangle sharing an edge with `T` (`T`
included).

Why this is enough (lemma `local_reduction`): if `T` is reducible through `e`, `f`, delete them.
A minimum cover of the rest plus `e`, `f` covers `G`, so `τ` drops by at most 2. A maximum packing
of the rest plus `T` is a packing of `G`, since a triangle sharing an edge with `T` contains `e`
or `f` and so is gone; hence `ν` drops by at least 1. Induction on `ν` then gives the bound for
every graph that has a reducible triangle, and what is left is `H1` (the base) and `H2`.

What `H2` leaves out: every graph with an edge in exactly one triangle (take `T` on that edge and
`e`, `f` its other two edges), a vertex of degree 3 inside a `K4`, and more generally every graph
in which the triangles around some triangle are covered by two edges. `K5` has no reducible
triangle (`ν = 2`, handled by `H1`), so `H2` is the conjecture on the graphs where the simplest
known reduction (a reducible set with one triangle, as in Puleo's work) fails. This is a
restriction of the open problem to a smaller class, not progress on the hard dense case. -/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1

open TuzaConjecture

/-- Tuza's bound for graphs with at most two pairwise edge-disjoint triangles. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), trianglePackingNumber G ≤ 2 →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

/-- Tuza's bound for graphs with `ν ≥ 3` and no reducible triangle: for every triangle `T` and
every two edges `e`, `f`, some triangle sharing an edge with `T` contains neither `e` nor `f`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 3 ≤ trianglePackingNumber G →
    (∀ T : Finset V, G.IsNClique 3 T → ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet,
      ∃ t : Finset V, G.IsNClique 3 t ∧ 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard ∧
        ¬ (∀ x ∈ e, x ∈ t) ∧ ¬ (∀ x ∈ f, x ∈ t)) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

section lemmas

variable {V : Type} [Fintype V]

lemma bdd (G : SimpleGraph V) :
    BddAbove {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n} :=
  ⟨Nat.card (Finset V), fun _ ⟨T, _, hT⟩ => hT ▸ Set.ncard_le_card T⟩

lemma packing_le (G : SimpleGraph V) {T : Set (Finset V)} (h : IsTrianglePacking G T) :
    T.ncard ≤ trianglePackingNumber G :=
  le_csSup (bdd G) ⟨T, h, rfl⟩

lemma exists_packing (G : SimpleGraph V) :
    ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = trianglePackingNumber G := by
  have hne : {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n}.Nonempty :=
    ⟨0, ∅, ⟨fun t ht => absurd ht (Set.notMem_empty t),
      fun t ht => absurd ht (Set.notMem_empty t)⟩, Set.ncard_empty _⟩
  exact Nat.sSup_mem hne (bdd G)

omit [Fintype V] in
lemma cover_ge (G : SimpleGraph V) {C : Set (Sym2 V)} (h : IsTriangleCover G C) :
    triangleCoverNumber G ≤ C.ncard :=
  Nat.sInf_le ⟨C, h, rfl⟩

omit [Fintype V] in
/-- The whole edge set is a triangle cover, so a minimum cover exists. -/
lemma exists_cover (G : SimpleGraph V) :
    ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = triangleCoverNumber G := by
  have hne : {n | ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = n}.Nonempty := by
    classical
    refine ⟨_, G.edgeSet, ⟨subset_rfl, fun t ht => ?_⟩, rfl⟩
    obtain ⟨a, b, c, hab, -, -, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
    refine ⟨s(a, b), hab, fun x hx => ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  exact Nat.sInf_mem hne

omit [Fintype V] in
/-- A triangle that survives the deletion of `e` and `f` contains neither of them. -/
lemma not_mem_of_deleteEdges (G : SimpleGraph V) {e f : Sym2 V} {t : Finset V}
    (ht : (G.deleteEdges {e, f}).IsNClique 3 t) (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) :
    ¬ (∀ x ∈ e, x ∈ t) ∧ ¬ (∀ x ∈ f, x ∈ t) := by
  have key : ∀ g : Sym2 V, g ∈ G.edgeSet → g ∈ ({e, f} : Set (Sym2 V)) →
      ¬ (∀ x ∈ g, x ∈ t) := by
    intro g hg hmem hall
    induction g using Sym2.ind with
    | _ p q =>
      have hpq : p ≠ q := G.ne_of_adj hg
      have hadj := ht.1 (Finset.mem_coe.2 (hall p (Sym2.mem_mk_left p q)))
        (Finset.mem_coe.2 (hall q (Sym2.mem_mk_right p q))) hpq
      rw [SimpleGraph.deleteEdges_adj] at hadj
      exact hadj.2 hmem
  exact ⟨key e he (Set.mem_insert e _), key f hf (Set.mem_insert_of_mem e rfl)⟩

omit [Fintype V] in
/-- A triangle of `G` containing neither `e` nor `f` is still a triangle after deleting them. -/
lemma isNClique_deleteEdges (G : SimpleGraph V) {e f : Sym2 V} {t : Finset V}
    (ht : G.IsNClique 3 t) (he : ¬ (∀ x ∈ e, x ∈ t)) (hf : ¬ (∀ x ∈ f, x ∈ t)) :
    (G.deleteEdges {e, f}).IsNClique 3 t := by
  refine ⟨fun u hu w hw huw => ?_, ht.2⟩
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨ht.1 hu hw huw, fun hmem => ?_⟩
  have hall : ∀ x ∈ s(u, w), x ∈ t := by
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Finset.mem_coe.1 hu
    · exact Finset.mem_coe.1 hw
  rcases hmem with h | h
  · exact he (h ▸ hall)
  · exact hf ((Set.mem_singleton_iff.mp h) ▸ hall)

/-- Local reduction: if the edges `e`, `f` meet every triangle sharing an edge with the triangle
`T`, deleting them lowers `τ` by at most two and `ν` by at least one. -/
lemma local_reduction (G : SimpleGraph V) {T : Finset V} (hT : G.IsNClique 3 T) {e f : Sym2 V}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet)
    (hred : ∀ t : Finset V, G.IsNClique 3 t → 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard →
      (∀ x ∈ e, x ∈ t) ∨ (∀ x ∈ f, x ∈ t)) :
    triangleCoverNumber G ≤ triangleCoverNumber (G.deleteEdges {e, f}) + 2 ∧
      trianglePackingNumber (G.deleteEdges {e, f}) + 1 ≤ trianglePackingNumber G := by
  have hle : G.deleteEdges {e, f} ≤ G := SimpleGraph.deleteEdges_le _
  constructor
  · -- a minimum cover of the rest, plus `e` and `f`
    obtain ⟨C, hC, hCc⟩ := exists_cover (G.deleteEdges {e, f})
    have hcov : IsTriangleCover G (C ∪ {e, f}) := by
      refine ⟨?_, fun t ht => ?_⟩
      · rintro g (hg | hg)
        · exact SimpleGraph.edgeSet_mono hle (hC.1 hg)
        · rcases hg with rfl | hg
          · exact he
          · exact (Set.mem_singleton_iff.mp hg) ▸ hf
      · by_cases h1 : ∀ x ∈ e, x ∈ t
        · exact ⟨e, Or.inr (Set.mem_insert e _), h1⟩
        by_cases h2 : ∀ x ∈ f, x ∈ t
        · exact ⟨f, Or.inr (Set.mem_insert_of_mem e rfl), h2⟩
        obtain ⟨g, hg, hgt⟩ := hC.2 t (isNClique_deleteEdges G ht h1 h2)
        exact ⟨g, Or.inl hg, hgt⟩
    have h1 := cover_ge G hcov
    have h2 := Set.ncard_union_le C ({e, f} : Set (Sym2 V))
    have h3 := Set.ncard_insert_le e ({f} : Set (Sym2 V))
    have h4 := Set.ncard_singleton f
    omega
  · -- a maximum packing of the rest, plus `T`
    obtain ⟨P, hP, hPc⟩ := exists_packing (G.deleteEdges {e, f})
    have hself : 2 ≤ ((T : Set V) ∩ (T : Set V)).ncard := by
      rw [Set.inter_self, Set.ncard_coe_finset, hT.card_eq]
      omega
    have hTP : T ∉ P := by
      intro hmem
      have hn := not_mem_of_deleteEdges G (hP.1 T hmem) he hf
      rcases hred T hT hself with h | h
      · exact hn.1 h
      · exact hn.2 h
    have hdisj : ∀ t ∈ P, ((t : Set V) ∩ (T : Set V)).ncard ≤ 1 := by
      intro t ht
      by_contra hlt
      have hn := not_mem_of_deleteEdges G (hP.1 t ht) he hf
      rcases hred t ((hP.1 t ht).mono hle) (by omega) with h | h
      · exact hn.1 h
      · exact hn.2 h
    have hpack : IsTrianglePacking G (insert T P) := by
      refine ⟨?_, ?_⟩
      · rintro t (rfl | ht)
        · exact hT
        · exact (hP.1 t ht).mono hle
      · rintro t1 (rfl | h1) t2 (rfl | h2) hne
        · exact absurd rfl hne
        · rw [Set.inter_comm]
          exact hdisj t2 h2
        · exact hdisj t1 h1
        · exact hP.2 t1 h1 t2 h2 hne
    have h1 := packing_le G hpack
    rw [Set.ncard_insert_of_notMem hTP (Set.toFinite P)] at h1
    omega

end lemmas
end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1
end

-- BEGIN TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1
section

-- Reduction TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1 of step TuzaConjecture.tuza_conjecture.R1.H2.R1.H2
-- Credit: @UrielSC26

/-! Target: Tuza's bound for graphs with `ν ≥ 3` and no reducible triangle. A triangle `T` is
reducible when two edges of `G` meet every triangle sharing an edge with `T`.

`H1`: a graph with `ν = 3` always has a reducible triangle. So the target is empty for `ν = 3`,
and together with the parent reduction this gives Tuza's bound for every graph with `ν = 3`.
`H2`: the target for `ν ≥ 4`.

`K5` (`ν = 2`) and `K6` (`ν = 4`) have no reducible triangle, so `H1` is special to `ν = 3` and
`H2` is not vacuous. `H1` is proved in the step file. `H2` is the open part: it is the conjecture
on the graphs where the one-triangle reduction fails, which includes the hard dense case. -/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1

open TuzaConjecture

/-- Every graph with exactly three pairwise edge-disjoint triangles has a reducible triangle: a
triangle `T` and two edges `e`, `f` that meet every triangle sharing an edge with `T`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), trianglePackingNumber G = 3 →
    ∃ T : Finset V, G.IsNClique 3 T ∧ ∃ e ∈ G.edgeSet, ∃ f ∈ G.edgeSet,
      ∀ t : Finset V, G.IsNClique 3 t → 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard →
        (∀ x ∈ e, x ∈ t) ∨ (∀ x ∈ f, x ∈ t)

/-- Tuza's bound for graphs with `ν ≥ 4` and no reducible triangle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 4 ≤ trianglePackingNumber G →
    (∀ T : Finset V, G.IsNClique 3 T → ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet,
      ∃ t : Finset V, G.IsNClique 3 t ∧ 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard ∧
        ¬ (∀ x ∈ e, x ∈ t) ∧ ¬ (∀ x ∈ f, x ∈ t)) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G
end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1
end
-- STEP TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H1
example : OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H1
-- END TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1

-- BEGIN UnionClosed.union_closed.R1
section

-- Reduction UnionClosed.union_closed.R1 of the union-closed sets conjecture (Frankl)
-- Credit: @marcusbuffett

/-!
# The union-closed sets conjecture: families with a small set, and the open rest

The conjecture says that a finite union-closed family other than `{∅}` has an element lying in at
least half of its members. `main` first transports the family to a ground set `Fin m` (only the
finitely many elements that occur matter), so the hypotheses are stated there. Two classical
cases (Sarvate and Renaud, On the union-closed sets conjecture, Ars Combin. 27 (1989)) are
separated from the rest.

* `H1`: if the family contains a singleton `{x}`, then `x` lies in at least half of the members
  (adding `x` maps the members without `x` injectively to the members with `x`).
* `H2`: if the family contains a two-element set `{x, y}`, then `x` or `y` lies in at least half
  of the members (adding both maps the members with neither injectively to the members with both).
* `H3`: families with no member of size one or two. This is the open conjecture and stays open.
-/

namespace OMA.R_UnionClosed_union_closed_R1

/-- A union-closed family with a singleton member. -/
def H1 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))) (x : Fin m),
    UnionClosed.IsUnionClosed A → {x} ∈ A →
    (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => x ∈ X)).card

/-- A union-closed family with a two-element member. -/
def H2 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))) (x y : Fin m), x ≠ y →
    UnionClosed.IsUnionClosed A → {x, y} ∈ A →
    (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => x ∈ X)).card ∨
      (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => y ∈ X)).card

/-- The open part: no member has one or two elements. -/
def H3 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))), A ≠ {∅} →
    UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (∃ X ∈ A, X ≠ ∅) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

lemma fin_case (h1 : H1) (h2 : H2) (h3 : H3) (m : ℕ) (A : Finset (Finset (Fin m)))
    (hne : A ≠ {∅}) (huc : UnionClosed.IsUnionClosed A) (hex : ∃ X ∈ A, X ≠ ∅) :
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card := by
  by_cases hsmall : ∃ X ∈ A, X.card = 1 ∨ X.card = 2
  · obtain ⟨X, hX, hc | hc⟩ := hsmall
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨x, h1 m A x huc hX⟩
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
      rcases h2 m A x y hxy huc hX with h | h
      · exact ⟨x, h⟩
      · exact ⟨y, h⟩
  · have hno : ∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2 := by
      intro X hX
      constructor
      · intro h
        exact hsmall ⟨X, hX, Or.inl h⟩
      · intro h
        exact hsmall ⟨X, hX, Or.inr h⟩
    exact h3 m A hne huc hno hex
end OMA.R_UnionClosed_union_closed_R1
end
-- STEP UnionClosed.union_closed.R1.H1
example : OMA.R_UnionClosed_union_closed_R1.H1 := by
  unfold OMA.R_UnionClosed_union_closed_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP UnionClosed.union_closed.R1.H1
-- STEP UnionClosed.union_closed.R1.H2
example : OMA.R_UnionClosed_union_closed_R1.H2 := by
  unfold OMA.R_UnionClosed_union_closed_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP UnionClosed.union_closed.R1.H2
-- END UnionClosed.union_closed.R1

-- BEGIN UnionClosed.union_closed.R1.H3.R1
section

/-!
# A restriction for each three-element member of a Frankl counterexample

Fix a three-element member S and group members by their part outside S. Among
the resulting families of traces on S, precisely six possible patterns have
mean trace size below three halves. Each consists of all subsets of one or two
of the three elements, together with S itself. If all three elements of S
occur in fewer than half of the family, at least three distinct outside parts
realize such patterns, or at least six when the family has even cardinality.
Each of those outside parts is itself a family member disjoint from S.

The second step retains the case in which every triple has enough witnesses.
-/
namespace OMA.R_UnionClosed_union_closed_R1_H3_R1

open Finset

def H1 : Prop := ∀ (m : ℕ) (A : Finset (Finset (Fin m))) (e : Fin 3 ↪ Fin m),
  UnionClosed.IsUnionClosed A → (univ : Finset (Fin 3)).map e ∈ A →
  (∀ i, 2 * (A.filter (fun X => e i ∈ X)).card < A.card) →
  let S := (univ : Finset (Fin 3)).map e
  let tr := fun X : Finset (Fin m) => (univ : Finset (Fin 3)).filter (fun i => e i ∈ X)
  let patterns := fun B : Finset (Fin m) => (A.filter (fun X => X \ S = B)).image tr
  let bad := A.filter fun B => Disjoint B S ∧ ∃ T ∈ (univ : Finset (Finset (Fin 3))),
    T.Nonempty ∧ T ≠ univ ∧ patterns B = insert univ T.powerset
  (if A.card % 2 = 0 then 6 else 3) ≤ bad.card

def H2 : Prop := ∀ (m : ℕ) (A : Finset (Finset (Fin m))), A ≠ {∅} →
  UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
  (∃ X ∈ A, X ≠ ∅) →
  (∀ e : Fin 3 ↪ Fin m, (univ : Finset (Fin 3)).map e ∈ A →
    let S := (univ : Finset (Fin 3)).map e
    let tr := fun X : Finset (Fin m) => (univ : Finset (Fin 3)).filter (fun i => e i ∈ X)
    let patterns := fun B : Finset (Fin m) => (A.filter (fun X => X \ S = B)).image tr
    let bad := A.filter fun B => Disjoint B S ∧ ∃ T ∈ (univ : Finset (Finset (Fin 3))),
      T.Nonempty ∧ T ≠ univ ∧ patterns B = insert univ T.powerset
    (if A.card % 2 = 0 then 6 else 3) ≤ bad.card) →
  ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

section Proof
end Proof
end OMA.R_UnionClosed_union_closed_R1_H3_R1
end
-- STEP UnionClosed.union_closed.R1.H3.R1.H1
example : OMA.R_UnionClosed_union_closed_R1_H3_R1.H1 := by
  unfold OMA.R_UnionClosed_union_closed_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP UnionClosed.union_closed.R1.H3.R1.H1
-- END UnionClosed.union_closed.R1.H3.R1

-- BEGIN UnionClosed.union_closed.R1.H3.R2
section

/-!
# Families of lattice boxes, in arbitrary dimension

If a single injective labeling identifies each nonempty member with an entire
lattice box, a pair of equal or adjacent grid points meets every nonempty
member. Union closure then implies that an element belongs to at least half
of the family. The residual covers the families without such a labeling.
-/
namespace OMA.R_UnionClosed_union_closed_R1_H3_R2

open Finset

def H1 : Prop := ∀ (m d : ℕ) (A : Finset (Finset (Fin m))) (e : Fin m ↪ (Fin d → ℤ)),
  UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →
  (∀ X ∈ A, X.Nonempty → ∃ lo hi : Fin d → ℤ, ∀ z : Fin d → ℤ,
    (∃ x ∈ X, e x = z) ↔ ∀ j, lo j ≤ z j ∧ z j ≤ hi j) →
  ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

def H2 : Prop := ∀ (m : ℕ) (A : Finset (Finset (Fin m))), A ≠ {∅} →
  UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
  (∃ X ∈ A, X ≠ ∅) →
  (¬ ∃ (d : ℕ) (e : Fin m ↪ (Fin d → ℤ)), ∀ X ∈ A, X.Nonempty →
    ∃ lo hi : Fin d → ℤ, ∀ z : Fin d → ℤ,
      (∃ x ∈ X, e x = z) ↔ ∀ j, lo j ≤ z j ∧ z j ≤ hi j) →
  ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

section Proof
end Proof
end OMA.R_UnionClosed_union_closed_R1_H3_R2
end
-- STEP UnionClosed.union_closed.R1.H3.R2.H1
example : OMA.R_UnionClosed_union_closed_R1_H3_R2.H1 := by
  unfold OMA.R_UnionClosed_union_closed_R1_H3_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP UnionClosed.union_closed.R1.H3.R2.H1
-- END UnionClosed.union_closed.R1.H3.R2

-- BEGIN UnionClosed.union_closed.R2
section

/-!
# Union-closed sets conjecture: three-block exchangeable families and the asymmetric residual

A finite union-closed family on `Fin m` is *3-block exchangeable* (or `≤ 3`-block symmetric)
if its ground set partitions into at most three color classes `c : Fin m → Fin 3` such that
membership of any set `X` depends only on its cardinality profile across the three blocks.
(1-block symmetric families are uniform/weight-dependent families; 2-block and 3-block families
include arbitrary products and coupled extensions across up to three symmetry classes.)

* `H1`: every non-trivial 3-block exchangeable finite union-closed family satisfies Frankl's
  `1/2` frequency bound (proved unconditionally via fiber-dominance telescoping over
  binomial differences).
* `H2`: the residual case of families that admit no `≤ 3`-block symmetry partition.
-/

namespace OMA.R_UnionClosed_union_closed_R2

/-- Finite union-closed families invariant under a partition of `Fin m` into at most three
exchangeable blocks. -/
def H1 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))), A ≠ {∅} →
    UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →
    (∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),
      (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →
      (X ∈ A ↔ Y ∈ A)) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

/-- The asymmetric residual: union-closed families without a 3-block exchangeable partition. -/
def H2 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))), A ≠ {∅} →
    UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →
    (¬ ∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),
      (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →
      (X ∈ A ↔ Y ∈ A)) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

lemma fin_case (h1 : H1) (h2 : H2) (m : ℕ) (A : Finset (Finset (Fin m)))
    (hne : A ≠ {∅}) (huc : UnionClosed.IsUnionClosed A) (hex : ∃ X ∈ A, X ≠ ∅) :
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card := by
  by_cases hblock : ∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),
      (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →
      (X ∈ A ↔ Y ∈ A)
  · exact h1 m A hne huc hex hblock
  · exact h2 m A hne huc hex hblock
end OMA.R_UnionClosed_union_closed_R2
end
-- STEP UnionClosed.union_closed.R2.H1
example : OMA.R_UnionClosed_union_closed_R2.H1 := by
  unfold OMA.R_UnionClosed_union_closed_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP UnionClosed.union_closed.R2.H1
-- END UnionClosed.union_closed.R2

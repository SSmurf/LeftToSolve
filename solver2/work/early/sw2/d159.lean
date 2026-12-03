import Mathlib
import FormalConjectures.Paper.RiemannHypothesisEquivalents
import FormalConjectures.Wikipedia.RowlandSequence
import FormalConjectures.Wikipedia.SatoTateConjecture
import FormalConjectures.Wikipedia.Schinzel
import FormalConjectures.Wikipedia.ScholzConjecture
import FormalConjectures.Wikipedia.Selfridge
import FormalConjectures.Wikipedia.SidorenkoConjecture
import FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture
set_option maxHeartbeats 40000

-- BEGIN RiemannHypothesis.weil_positivity_criterion_rhs.R1
section

-- Reduction RiemannHypothesis.weil_positivity_criterion_rhs.R1 of RiemannHypothesis
-- Credit: @kyka776
/-!
The Guinand–Weil explicit formula expresses the sum of local Weil terms as a sum over
the nontrivial zeros, counted with multiplicity. For a test function convolved with its
reflection, the two pole terms vanish. A zero on the critical line pairs a transform
value with its complex conjugate, making the negative of the zero sum nonpositive.
-/

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1

open MeasureTheory RiemannHypothesis
open scoped CompactlySupported ComplexConjugate ContDiff Convolution

def H1 : Prop := RiemannHypothesis

/-- The explicit formula for real smooth test functions in the upstream normalization.
The two factors in the zero term are the transforms of a function and its reflection. -/
def H2 : Prop :=
  ∀ (g : C_c(ℝ, ℝ)), ContDiff ℝ ∞ g → IsTestFunction g →
    let F (z : ℂ) := ∫ x : ℝ, (g x : ℂ) * Complex.exp ((z - (1 / 2 : ℝ)) * (x : ℂ))
    weilArchimedean (g ⋆ fun x ↦ g (-x)) +
      ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) =
      -(∑' z : {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0},
        (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) * (F z * F (1 - (z : ℂ))).re)

lemma transform_reflection (g : ℝ → ℝ) {z : ℂ} (hz : z.re = 1 / 2) :
    (∫ x : ℝ, (g x : ℂ) * Complex.exp (((1 - z) - (1 / 2 : ℝ)) * (x : ℂ))) =
      conj (∫ x : ℝ, (g x : ℂ) * Complex.exp ((z - (1 / 2 : ℝ)) * (x : ℂ))) := by
  have hshift : (1 - z) - (1 / 2 : ℝ) = conj (z - (1 / 2 : ℝ)) := by
    apply Complex.ext
    · norm_num [Complex.sub_re, hz]
    · simp
  rw [hshift, ← integral_conj]
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1
end
-- STEP RiemannHypothesis.weil_positivity_criterion_rhs.R1.H2
example : OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1.H2 := by
  unfold OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RiemannHypothesis.weil_positivity_criterion_rhs.R1.H2
-- END RiemannHypothesis.weil_positivity_criterion_rhs.R1

-- BEGIN RowlandSequence.rowland_generates_all_odd_primes.R1
section

/-!
# Rowland's conjecture: split off the odd primes up to 13

The odd primes 3, 5, 7, 11, 13 first occur as Rowland increments d(n) at n = 6, 5, 105, 11, 117
(a finite computation). H1 records them, H2 is the open part: every odd prime p > 13 occurs
(17 first appears at n = 242879; 31 and 41 have not been seen below n = 2·10^6).
-/

-- Credit: @dogaozden

namespace OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1

/-- The odd primes up to 13 occur as increments. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≤ 13 → ∃ n : ℕ, 2 ≤ n ∧ RowlandSequence.rowlandDiff n = p

/-- The open part: every odd prime above 13 occurs. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 13 < p → ∃ n : ℕ, 2 ≤ n ∧ RowlandSequence.rowlandDiff n = p
end OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1
end
-- STEP RowlandSequence.rowland_generates_all_odd_primes.R1.H1
example : OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1.H1 := by
  unfold OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP RowlandSequence.rowland_generates_all_odd_primes.R1.H1
-- END RowlandSequence.rowland_generates_all_odd_primes.R1

-- BEGIN SatoTateConjecture.satoTate_conjecture.R1
section

-- Credit: @marcusbuffett
namespace OMA.R_SatoTateConjecture_satoTate_conjecture_R1
open Real Filter SatoTateConjecture
open scoped Classical

/-- Equidistribution of Frobenius angles for a non-CM elliptic curve. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ HasCM E →
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ π →
    Tendsto (fun N : ℕ =>
      ((((Nat.primesBelow N).filter fun p =>
        ∃ θ ∈ Set.Icc u v, normalisedAp E p = cos θ).card : ℝ) /
        ((Nat.primesBelow N).card : ℝ))) atTop
      (nhds (2 / π * ∫ θ in u..v, sin θ ^ 2))

/-- Pushforward of the angular Sato–Tate density by cosine. -/
def H2 : Prop :=
  ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
    2 / π * (∫ θ in arccos b..arccos a, sin θ ^ 2) = satoTateMeasure a b
end OMA.R_SatoTateConjecture_satoTate_conjecture_R1
end
-- STEP SatoTateConjecture.satoTate_conjecture.R1.H2
example : OMA.R_SatoTateConjecture_satoTate_conjecture_R1.H2 := by
  unfold OMA.R_SatoTateConjecture_satoTate_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP SatoTateConjecture.satoTate_conjecture.R1.H2
-- END SatoTateConjecture.satoTate_conjecture.R1

-- BEGIN Schinzel.schinzel_conjecture.R1
section

-- Reduction Schinzel.schinzel_conjecture.R1 of Schinzel's hypothesis H
-- Credit: @marcusbuffett

/-!
# Schinzel's hypothesis H: one linear polynomial is Dirichlet's theorem, and the open rest

The hypothesis says that finitely many irreducible integer polynomials with positive leading
coefficients, with no fixed prime divisor of their product, are simultaneously prime for
infinitely many arguments.

* `H1` (Dirichlet 1837): the hypothesis for at most one polynomial, of degree one.
* `H2`: every other case (two or more polynomials, or a polynomial of degree at least two).
  This is open.
-/

namespace OMA.R_Schinzel_schinzel_conjecture_R1

open Polynomial

/-- At most one polynomial, of degree one: Dirichlet's theorem. -/
def H1 : Prop :=
  ∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
    fs.card ≤ 1 → (∀ f ∈ fs, f.natDegree = 1) →
    Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

/-- The open part: everything else. -/
def H2 : Prop :=
  ∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
    ¬ (fs.card ≤ 1 ∧ ∀ f ∈ fs, f.natDegree = 1) →
    Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}
end OMA.R_Schinzel_schinzel_conjecture_R1
end
-- STEP Schinzel.schinzel_conjecture.R1.H1
example : OMA.R_Schinzel_schinzel_conjecture_R1.H1 := by
  unfold OMA.R_Schinzel_schinzel_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Schinzel.schinzel_conjecture.R1.H1
-- END Schinzel.schinzel_conjecture.R1

-- BEGIN ScholzConjecture.scholz_conjecture.R1
section

-- Reduction ScholzConjecture.scholz_conjecture.R1 of Scholz conjecture on addition chains
-- Credit: @jagong-cmu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Split by whether n has an optimal star chain (Brauer 1939 covers that case) -/
namespace OMA.R_ScholzConjecture_scholz_conjecture_R1

-- Every n with an optimal star chain: a chain of length l(n) in which each entry is the
-- previous entry plus some chain entry. Brauer proved the bound for these n.
def H1 : Prop := ∀ n : ℕ, 0 < n →
  (∃ cs : List ℕ, IsAdditionChain cs ∧ cs.getLast? = some n ∧
    cs.length = additionChainLength n + 1 ∧
    ∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j) →
  additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n

-- Every n with no optimal star chain (the least such n is 12509). This case is open.
def H2 : Prop := ∀ n : ℕ, 0 < n →
  ¬ (∃ cs : List ℕ, IsAdditionChain cs ∧ cs.getLast? = some n ∧
    cs.length = additionChainLength n + 1 ∧
    ∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j) →
  additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n
end OMA.R_ScholzConjecture_scholz_conjecture_R1
end
-- STEP ScholzConjecture.scholz_conjecture.R1.H1
example : OMA.R_ScholzConjecture_scholz_conjecture_R1.H1 := by
  unfold OMA.R_ScholzConjecture_scholz_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ScholzConjecture.scholz_conjecture.R1.H1
-- END ScholzConjecture.scholz_conjecture.R1

-- BEGIN Selfridge.selfridge_conjecture.R1
section

-- Reduction Selfridge.selfridge_conjecture.R1 of the PSW (Selfridge) conjecture
-- Credit: @marcusbuffett

/-!
# The PSW conjecture: a kernel-checked initial range, and the open rest

The conjecture says that an odd `p ≡ ±2 (mod 5)` with `2 ^ (p - 1) ≡ 1 (mod p)` and
`F_(p + 1) ≡ 0 (mod p)` is prime.

* `H1`: this holds for `p ≤ 10000`. Checked inside the Lean kernel: every candidate is prime,
  or fails the Fermat test, or fails the Fibonacci test.
* `H2`: it holds for every `p > 10000`. This is the open conjecture (no counterexample is known,
  and it has been checked numerically very far; the range here is only what is cheap in the
  kernel).
-/

namespace OMA.R_Selfridge_selfridge_conjecture_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 10000 → Selfridge.IsSelfridge p → p.Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ p : ℕ, 10000 < p → Selfridge.IsSelfridge p → p.Prime
end OMA.R_Selfridge_selfridge_conjecture_R1
end
-- STEP Selfridge.selfridge_conjecture.R1.H1
example : OMA.R_Selfridge_selfridge_conjecture_R1.H1 := by
  unfold OMA.R_Selfridge_selfridge_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Selfridge.selfridge_conjecture.R1.H1
-- END Selfridge.selfridge_conjecture.R1

-- BEGIN Selfridge.selfridge_seq_conjecture.R1
section

-- Credit: @Optymyzt
namespace OMA.R_Selfridge_selfridge_seq_conjecture_R1

-- Six pairwise coprime divisors of F12 and a coprime cofactor that is
-- composite and not a perfect power give this lower bound.
def H1 : Prop := 8 ≤ Selfridge.fermatFactors 12

-- Any later Fermat number with at most seven distinct prime factors suffices.
def H2 : Prop := ∃ n : ℕ, 12 < n ∧ Selfridge.fermatFactors n ≤ 7
end OMA.R_Selfridge_selfridge_seq_conjecture_R1
end
-- STEP Selfridge.selfridge_seq_conjecture.R1.H1
example : OMA.R_Selfridge_selfridge_seq_conjecture_R1.H1 := by
  unfold OMA.R_Selfridge_selfridge_seq_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Selfridge.selfridge_seq_conjecture.R1.H1
-- END Selfridge.selfridge_seq_conjecture.R1

-- BEGIN SidorenkoConjecture.sidorenko_conjecture_graphon.R1
section

/-!
# From a finite Sidorenko counterexample to a graphon counterexample

H1 is the finite counterexample theorem proved in OpenAI's 2026 paper.
H2 realizes a finite host on the unit interval while preserving both
densities for every finite test graph. Applying the proposed graphon
inequality to this realization would give the refuted finite inequality.

Source for H1: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Sidorenko/RandomHost.lean
Reduction and density transfer by @Deldor14.
-/

namespace OMA.R_SidorenkoConjecture_sidorenko_conjecture_graphon_R1
open SimpleGraph LimitObjects

/-- The finite counterexample theorem of the cited paper. -/
def H1 : Prop := ¬ ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty W] (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel G.Adj], H.IsBipartite →
    homDensity (completeGraph (Fin 2)) G ^ H.edgeFinset.card ≤ homDensity H G

/-- Realization of every nonempty finite host, with both densities preserved. -/
def H2 : Prop := ∀ {V W : Type} [Fintype V] [Fintype W] [Nonempty W]
  [DecidableEq V] [DecidableEq W] (H : SimpleGraph V) [DecidableRel H.Adj]
  (G : SimpleGraph W) [DecidableRel G.Adj], ∃ S : Graphon,
    graphonEdgeDensity S = homDensity (completeGraph (Fin 2)) G ∧
    graphonHomDensity H S = homDensity H G

open MeasureTheory Filter
universe u

/-- Change of coordinates for graphon densities. Adapted to arbitrary finite vertex
universes from @TheWaler's proof of the tree case in Left to Solve. -/
private lemma graphonHomDensity_congr_iso {V : Type*} [Fintype V] [DecidableEq V]
    {T : Type*} [Fintype T] [DecidableEq T] (H : SimpleGraph V) [DecidableRel H.Adj]
    (H' : SimpleGraph T) [DecidableRel H'.Adj]
    (iso : H ≃g H') (W : Graphon) :
    H'.edgeFinset.card = H.edgeFinset.card ∧ graphonHomDensity H' W = graphonHomDensity H W := by
  let e : V ≃ T := iso.toEquiv
  have hedges : H'.edgeFinset = H.edgeFinset.image (Sym2.map e) := by
    ext s
    induction s using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_image]
      constructor
      · intro hab
        refine ⟨s(e.symm a, e.symm b), ?_, by simp⟩
        have hrel : H'.Adj (iso (e.symm a)) (iso (e.symm b)) := by
          rw [show iso (e.symm a) = a from iso.apply_symm_apply a,
            show iso (e.symm b) = b from iso.apply_symm_apply b]
          exact hab
        exact (iso.map_rel_iff).mp hrel
      · rintro ⟨s', hs', hmap⟩
        induction s' using Sym2.ind with
        | _ u v =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (iso.map_rel_iff).mpr hs'
          · exact ((iso.map_rel_iff).mpr hs').symm
  have hcard : H'.edgeFinset.card = H.edgeFinset.card := by
    rw [hedges, Finset.card_image_of_injective _ (Sym2.map.injective e.injective)]
  refine ⟨hcard, ?_⟩
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : T => LimitObjects.UnitInterval) e)
      (Measure.pi fun _ : V => (volume : Measure LimitObjects.UnitInterval)) (Measure.pi fun _ : T => (volume : Measure LimitObjects.UnitInterval)) :=
    measurePreserving_piCongrLeft (fun _ : T => (volume : Measure LimitObjects.UnitInterval)) e
  have hFmeas : Measurable (fun x : T → LimitObjects.UnitInterval => graphonHomIntegrand H' W x) :=
    Finset.measurable_prod H'.edgeFinset fun s _ => by
      induction s using Sym2.ind with
      | _ a b =>
        exact measurable_subtype_coe.comp (W.measurable.comp
          ((measurable_pi_apply a).prodMk (measurable_pi_apply b)))
  have hint_eq : ∀ x : V → LimitObjects.UnitInterval,
      graphonHomIntegrand H' W (MeasurableEquiv.piCongrLeft (fun _ : T => LimitObjects.UnitInterval) e x) =
        graphonHomIntegrand H W x := by
    intro x
    unfold graphonHomIntegrand
    rw [hedges, Finset.prod_image (fun _ _ _ _ h => Sym2.map.injective e.injective h)]
    refine Finset.prod_congr rfl fun s _ => ?_
    induction s using Sym2.ind with
    | _ u v =>
      simp [Graphon.evalEdge, MeasurableEquiv.piCongrLeft]
  unfold graphonHomDensity
  change ∫ x, graphonHomIntegrand H' W x ∂(Measure.pi fun _ : T => (volume : Measure LimitObjects.UnitInterval)) =
    ∫ x, graphonHomIntegrand H W x ∂(Measure.pi fun _ : V => (volume : Measure LimitObjects.UnitInterval))
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hFmeas.aestronglyMeasurable)]
  exact integral_congr_ae (Filter.Eventually.of_forall hint_eq)

private lemma small_inequality
    (allGraphons : ∀ {T : Type u} [Fintype T] [DecidableEq T] (J : SimpleGraph T)
      [DecidableRel J.Adj], J.IsBipartite → ∀ S : Graphon,
      graphonEdgeDensity S ^ J.edgeFinset.card ≤ graphonHomDensity J S)
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (bip : H.IsBipartite) (S : Graphon) :
    graphonEdgeDensity S ^ H.edgeFinset.card ≤ graphonHomDensity H S := by
  classical
  let e : V ≃ ULift.{u} V := Equiv.ulift.symm
  let J := H.comap e.symm
  let iso : H ≃g J := { toEquiv := e, map_rel_iff' := by intro x y; simp [J] }
  have bipJ : J.IsBipartite := SimpleGraph.Colorable.of_hom iso.symm.toHom bip
  obtain ⟨edges,density⟩ := graphonHomDensity_congr_iso H J iso S
  rw [← edges, ← density]
  exact allGraphons J bipJ S
end OMA.R_SidorenkoConjecture_sidorenko_conjecture_graphon_R1
end
-- STEP SidorenkoConjecture.sidorenko_conjecture_graphon.R1.H2
example : OMA.R_SidorenkoConjecture_sidorenko_conjecture_graphon_R1.H2 := by
  unfold OMA.R_SidorenkoConjecture_sidorenko_conjecture_graphon_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP SidorenkoConjecture.sidorenko_conjecture_graphon.R1.H2
-- END SidorenkoConjecture.sidorenko_conjecture_graphon.R1

-- BEGIN SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1
section

-- Reduction SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.
-- Credit: @marcusbuffett

/-!
# Tournament anti-Sidorenko for trees (finite tournaments): stars versus the rest

Split by the shape of the tree.

* `H1` (proved in the step): every star `K_{1,k}` (a tree all of whose edges contain one centre)
  has an orientation with `t(T, G) ≤ 2^{-k}` for every finite tournament `G`. Orient `⌈k/2⌉`
  leaves out of the centre and `⌊k/2⌋` into it; homomorphisms are counted by the image `x` of the
  centre, giving `Σ_x d⁺(x)^{⌈k/2⌉} d⁻(x)^{⌊k/2⌋}`. As `d⁺(x) + d⁻(x) = |G| - 1` and
  `Σ_x d⁺(x) = |G|(|G|-1)/2`, AM-GM gives at most `|G|^{k+1} / 2^k`. For odd `k` every vertex of
  the star has odd degree, so this is not covered by the solved single-even-degree case.
* `H2` (open core): the same statement for trees that are not stars (diameter at least 3).

`main` relabels the tree to `Fin (card V)` and the tournament to `Fin (card W)` (hom counts and
densities are invariant under relabelling) and splits on the shape of the tree.
This is the star case of the conjecture, not progress on the general tree case.
-/

namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1

open scoped Classical in
/-- Stars satisfy the TAS inequality for finite tournaments. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → (∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) →
      ∃ D : Digraph V, D.IsOrientation T ∧
        ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
          G.IsTournament → Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

open scoped Classical in
/-- Trees that are not stars satisfy the TAS inequality for finite tournaments (open). -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) →
      ∃ D : Digraph V, D.IsOrientation T ∧
        ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
          G.IsTournament → Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card


lemma hom_ext {V W : Type*} {D : Digraph V} {G : Digraph W} {f g : D →g G}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

/-- Relabelling the source digraph does not change the hom count. -/
lemma homCount_comap {V V' W : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    [Fintype W] [DecidableEq W] (e : V ≃ V') (D' : Digraph V') (D : Digraph V)
    (hD : ∀ u v, D.Adj u v ↔ D'.Adj (e u) (e v)) (G : Digraph W) [DecidableRel D.Adj]
    [DecidableRel D'.Adj] [DecidableRel G.Adj] :
    Digraph.homCount D G = Digraph.homCount D' G := by
  unfold Digraph.homCount
  refine Fintype.card_congr
    { toFun := fun f => ⟨fun v' => f.toFun (e.symm v'), fun {u v} h => f.map_adj' ((hD _ _).2
        (by simpa using h))⟩
      invFun := fun g => ⟨fun v => g.toFun (e v), fun {u v} h => g.map_adj' ((hD _ _).1 h)⟩
      left_inv := fun f => hom_ext (by funext v; simp)
      right_inv := fun g => hom_ext (by funext v; simp) }

/-- Relabelling the host digraph does not change the hom count. -/
lemma homCount_map {V W W' : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype W'] [DecidableEq W'] (σ : W ≃ W') (G : Digraph W) (G' : Digraph W')
    (hG : ∀ x y, G.Adj x y ↔ G'.Adj (σ x) (σ y)) (D : Digraph V) [DecidableRel D.Adj]
    [DecidableRel G.Adj] [DecidableRel G'.Adj] :
    Digraph.homCount D G = Digraph.homCount D G' := by
  unfold Digraph.homCount
  refine Fintype.card_congr
    { toFun := fun f => ⟨fun v => σ (f.toFun v), fun {u v} h => (hG _ _).1 (f.map_adj' h)⟩
      invFun := fun g => ⟨fun v => σ.symm (g.toFun v), fun {u v} h => (hG _ _).2
        (by simpa using g.map_adj' h)⟩
      left_inv := fun f => hom_ext (by funext v; simp)
      right_inv := fun g => hom_ext (by funext v; simp) }

lemma homDensity_comap {V V' W : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    [Fintype W] [DecidableEq W] (e : V ≃ V') (D' : Digraph V') (D : Digraph V)
    (hD : ∀ u v, D.Adj u v ↔ D'.Adj (e u) (e v)) (G : Digraph W) [DecidableRel D.Adj]
    [DecidableRel D'.Adj] [DecidableRel G.Adj] :
    Digraph.homDensity D G = Digraph.homDensity D' G := by
  unfold Digraph.homDensity
  rw [homCount_comap e D' D hD G, Fintype.card_congr e]

lemma homDensity_map {V W W' : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype W'] [DecidableEq W'] (σ : W ≃ W') (G : Digraph W) (G' : Digraph W')
    (hG : ∀ x y, G.Adj x y ↔ G'.Adj (σ x) (σ y)) (D : Digraph V) [DecidableRel D.Adj]
    [DecidableRel G.Adj] [DecidableRel G'.Adj] :
    Digraph.homDensity D G = Digraph.homDensity D G' := by
  unfold Digraph.homDensity
  rw [homCount_map σ G G' hG D, Fintype.card_congr σ]
end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1
end
-- STEP SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H1
example : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1.H1 := by
  unfold OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H1
-- END SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1

-- BEGIN SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton.R1
section

-- Reduction SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton.R1.
-- Credit: @marcusbuffett

/-!
# Tournament anti-Sidorenko for trees (tournamenton form): stars versus the rest

Split by the shape of the tree.

* `H1` (proved in the step): every star `K_{1,k}` (a tree all of whose edges contain one centre)
  has an orientation with `t(T, W) ≤ 2^{-k}` for every tournamenton `W`. Orient
  `⌈k/2⌉` leaves out of the centre and `⌊k/2⌋` into it; by Fubini the density is
  `∫ d(x)^{⌈k/2⌉} (1 - d(x))^{⌊k/2⌋} dx` with `d(x) = ∫ W(x, y) dy`, and
  `d (1 - d) ≤ 1/4` together with `∫ d = 1/2` (from `W(x, y) + W(y, x) = 1`) gives `2^{-k}`.
* `H2` (open core): the same statement for trees that are not stars (diameter at least 3).

`main` transports an arbitrary finite vertex type to `Fin (card V)` and splits on the shape.
This is the star case of the conjecture, not progress on the general tree case.
-/

namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1

open LimitObjects MeasureTheory

open scoped Classical in
/-- Stars satisfy the tournamenton TAS inequality. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → (∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) →
      ∃ D : Digraph V, D.IsOrientation T ∧
        ∀ W : Tournamenton, tournamentonHomDensity D W ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

open scoped Classical in
/-- Trees that are not stars satisfy the tournamenton TAS inequality (open). -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) →
      ∃ D : Digraph V, D.IsOrientation T ∧
        ∀ W : Tournamenton, tournamentonHomDensity D W ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

/-- The tournamenton density is invariant under relabelling the vertices. -/
lemma density_comap {V : Type*} {V' : Type*} [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] (e : V ≃ V') (D' : Digraph V') (D : Digraph V)
    (hD : ∀ u v, D.Adj u v ↔ D'.Adj (e u) (e v)) [DecidableRel D.Adj] [DecidableRel D'.Adj]
    (W : Tournamenton) : tournamentonHomDensity D W = tournamentonHomDensity D' W := by
  unfold tournamentonHomDensity
  have hmp := measurePreserving_piCongrLeft (fun _ : V' => (volume : Measure unitInterval)) e
  rw [← hmp.integral_comp' (tournamentonHomIntegrand D' W)]
  congr 1
  funext x
  unfold tournamentonHomIntegrand
  refine Finset.prod_nbij (fun p => (e p.1, e p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [digraphEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (hD _ _).1 hp
  · intro a _ b _ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  · intro q hq
    refine ⟨(e.symm q.1, e.symm q.2), ?_, by simp⟩
    simp only [digraphEdgeFinset, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hq ⊢
    rw [hD]
    simpa using hq
  · intro p _
    simp only [MeasurableEquiv.coe_piCongrLeft]
    rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1
end
-- STEP SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton.R1.H1
example : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1.H1 := by
  unfold OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_tournamenton_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton.R1.H1
-- END SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton.R1

-- ANC R SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1
section

open SierpinskiEgyptianFractionConjecture

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1

lemma decomposition_of_identity {n x y z : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 5 * x * y * z = n * (y * z + x * z + x * y)) :
    HasSierpinskiDecomposition n := by
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  have hq : (5 : ℚ) * x * y * z =
      (n : ℚ) * ((y : ℚ) * z + (x : ℚ) * z + (x : ℚ) * y) := by
    exact_mod_cast h
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  field_simp [hn', hx', hy', hz']
  linear_combination hq

lemma class_five_three (k : ℕ) : HasSierpinskiDecomposition (5 * k + 3) := by
  let n := 5 * k + 3
  let a := k + 1
  apply decomposition_of_identity (x := a) (y := n * a) (z := n * a)
  all_goals try dsimp [n, a]
  all_goals first | positivity | ring

lemma class_five_four (k : ℕ) : HasSierpinskiDecomposition (5 * k + 4) := by
  let n := 5 * k + 4
  let a := k + 1
  apply decomposition_of_identity (x := a) (y := 2 * n * a) (z := 2 * n * a)
  all_goals try dsimp [n, a]
  all_goals first | positivity | ring

lemma class_ten_seven (k : ℕ) : HasSierpinskiDecomposition (10 * k + 7) := by
  let n := 10 * k + 7
  let a := 2 * (k + 1)
  apply decomposition_of_identity (x := a) (y := n * (k + 1)) (z := n * a)
  all_goals try dsimp [n, a]
  all_goals first | positivity | ring

lemma class_fifteen_eleven (k : ℕ) : HasSierpinskiDecomposition (15 * k + 11) := by
  let n := 15 * k + 11
  let a := 3 * (k + 1)
  apply decomposition_of_identity (x := a) (y := n * (k + 1)) (z := n * a)
  all_goals try dsimp [n, a]
  all_goals first | positivity | ring

lemma class_twenty_eleven (k : ℕ) : HasSierpinskiDecomposition (20 * k + 11) := by
  let n := 20 * k + 11
  let a := 4 * k + 3
  let b := k + 1
  apply decomposition_of_identity (x := a) (y := n * b) (z := n * a * b)
  all_goals try dsimp [n, a, b]
  all_goals first | positivity | ring

lemma prime_outside_one_mod_sixty (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hnot : p % 60 ≠ 1) : HasSierpinskiDecomposition p := by
  have nonzero (d : ℕ) (hd : 2 ≤ d) (hd' : d ≤ 5) : p % d ≠ 0 := by
    intro hdvd
    have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdvd)
    omega
  have classes : ∀ r : Fin 60, r.val % 2 = 0 ∨ r.val % 3 = 0 ∨ r.val % 5 = 0 ∨
      r.val = 1 ∨ r.val % 5 = 3 ∨ r.val % 5 = 4 ∨ r.val % 10 = 7 ∨
      r.val % 15 = 11 ∨ r.val % 20 = 11 := by decide
  have h := classes ⟨p % 60, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 60),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 60), Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 60),
    Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 60), Nat.mod_mod_of_dvd _ (by decide : 15 ∣ 60),
    Nat.mod_mod_of_dvd _ (by decide : 20 ∣ 60)] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · exact (nonzero 2 (by decide) (by decide) h).elim
  · exact (nonzero 3 (by decide) (by decide) h).elim
  · exact (nonzero 5 (by decide) (by decide) h).elim
  · exact (hnot h).elim
  · convert class_five_three (p / 5) using 1
    omega
  · convert class_five_four (p / 5) using 1
    omega
  · convert class_ten_seven (p / 10) using 1
    omega
  · convert class_fifteen_eleven (p / 15) using 1
    omega
  · convert class_twenty_eleven (p / 20) using 1
    omega

lemma class_one_eighty_sixty_one (k : ℕ) :
    HasSierpinskiDecomposition (180 * k + 61) := by
  let n := 180 * k + 61
  let a := 36 * k + 14
  let b := 720 * k ^ 2 + 524 * k + 95
  apply decomposition_of_identity (x := a) (y := b) (z := b * n * a)
  all_goals try dsimp [n, a, b]
  all_goals first | positivity | ring

lemma class_one_eighty_one_twenty_one (k : ℕ) :
    HasSierpinskiDecomposition (180 * k + 121) := by
  let n := 180 * k + 121
  let a := 36 * k + 26
  let b := 4 * k + 3
  apply decomposition_of_identity (x := a) (y := n * b) (z := n * a * b)
  all_goals try dsimp [n, a, b]
  all_goals first | positivity | ring

lemma prime_outside_one_mod_one_eighty (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hnot : p % 180 ≠ 1) : HasSierpinskiDecomposition p := by
  by_cases h : p % 60 = 1
  · have hr : p % 180 % 60 = 1 := by
      simpa only [Nat.mod_mod_of_dvd _ (by decide : 60 ∣ 180)] using h
    have hrange : p % 180 < 180 := Nat.mod_lt _ (by decide)
    have hrest : p % 180 = 61 ∨ p % 180 = 121 := by omega
    rcases hrest with h61 | h121
    · convert class_one_eighty_sixty_one (p / 180) using 1
      omega
    · convert class_one_eighty_one_twenty_one (p / 180) using 1
      omega
  · exact prime_outside_one_mod_sixty p hp hp5 h

-- Write 5/p = 1/a + t/(pa). For a divisor q of pa with q+1 = tb,
-- put c = pa/q. Then t/(pa) = 1/(cb) + 1/(pab).
lemma decomposition_of_remainder {p a t q : ℕ} (hp : 0 < p) (ha : 0 < a)
    (hpa : 5 * a = p + t) (hd : q ∣ p * a) (ht : t ∣ q + 1) :
    HasSierpinskiDecomposition p := by
  obtain ⟨c, hc⟩ := hd
  obtain ⟨b, hb⟩ := ht
  have hprod := Nat.mul_pos hp ha
  have hcp : 0 < c := by
    by_contra! hz
    have : c = 0 := by omega
    rw [this, Nat.mul_zero] at hc
    omega
  have hbp : 0 < b := by
    by_contra! hz
    have : b = 0 := by omega
    simp [this] at hb
  have hsum : t * (c * b) = p * a + c := by
    calc
      t * (c * b) = (t * b) * c := by ring
      _ = p * a + c := by rw [← hb, add_mul, one_mul, ← hc]
  apply decomposition_of_identity (x := a) (y := c*b) (z := p*a*b)
    hp ha (by positivity) (by positivity)
  calc
    5 * a * (c*b) * (p*a*b) = p * (c*b) * (p*a*b) + (p*a*b) * (t*(c*b)) := by
      rw [hpa]
      ring
    _ = _ := by rw [hsum]; ring

-- For p = 180k+1 up to 18001, the finite search chooses a small offset, then
-- tests six candidate divisors. Every returned certificate is checked by divisibility.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma initial_progression (k : ℕ) (hk : 0 < k) (hub : k ≤ 100) :
    HasSierpinskiDecomposition (180 * k + 1) := by
  let divisors (p a t j : ℕ) :=
    [t*j-1, (p*a)/j, a*j, p*j, a/j, p/j]
  have certified : ∀ i : Fin 100, ∃ s : Fin 5, ∃ v : Fin 34,
      let p := 180 * (i.val + 1) + 1
      let a := 36 * (i.val + 1) + 1 + s.val
      let t := 4 + 5 * s.val
      (divisors p a t (v.val + 1)).any (fun q => decide (q ∣ p*a ∧ t ∣ q+1)) = true := by
    decide +kernel
  obtain ⟨i, hi⟩ : ∃ i : Fin 100, k = i.val + 1 := ⟨⟨k-1, by omega⟩, by simp; omega⟩
  subst k
  obtain ⟨s, v, hv⟩ := certified i
  obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hv
  obtain ⟨hd, ht⟩ := of_decide_eq_true hq
  apply decomposition_of_remainder (a := 36 * (i.val+1) + 1 + s.val) (q := q)
    (t := 4 + 5*s.val) (by positivity) (by positivity) _ hd ht
  omega

-- If q = 4j+3 divides a = (p+4)/5, then 4/q splits as
-- 1/(j+1) + 1/(q*(j+1)). Scale this identity by the cofactor and by p.
lemma decomposition_of_divisor {p a q : ℕ} (hp : 0 < p) (ha : 5 * a = p + 4)
    (hq : q % 4 = 3) (hd : q ∣ a) : HasSierpinskiDecomposition p := by
  apply decomposition_of_remainder (a := a) (t := 4) (q := q)
    hp (by omega) ha (hd.trans (dvd_mul_left a p))
  exact ⟨q / 4 + 1, by omega⟩

lemma scale_decomposition {p k : ℕ} (hk : 0 < k) (h : HasSierpinskiDecomposition p) :
    HasSierpinskiDecomposition (p * k) := by
  obtain ⟨x, y, z, hx, hy, hz, he⟩ := h
  refine ⟨x * k, y * k, z * k, Nat.mul_pos hx hk, Nat.mul_pos hy hk,
    Nat.mul_pos hz hk, ?_⟩
  simp only [Nat.cast_mul, ← div_div, ← add_div, he]

-- The first remaining family has two linked primes, p and (p+4)/5.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 180 = 1 → 18001 < p → ((p + 4) / 5).Prime → HasSierpinskiDecomposition p

-- In the second family the cofactor is composite and has no divisor congruent to 3 modulo 4.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →
    (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) → HasSierpinskiDecomposition p
end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1
end

-- ANC R SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1
section

open SierpinskiEgyptianFractionConjecture

-- Reduction SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1
-- Credit: @theojk
-- Uses decomposition_of_identity from the parent reduction.

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1

lemma sum_of_factorization {n u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : (5 * u - 1) * (5 * v - 1) = 5 * n + 1) :
    5 * (u * v) = n + u + v := by
  have hu' : (5 * u - 1) + 1 = 5 * u := by omega
  have hv' : (5 * v - 1) + 1 = 5 * v := by omega
  have hprod : 25 * (u * v) = (5 * n + 1) + (5 * u - 1) + (5 * v - 1) + 1 := by
    calc
      25 * (u * v) = ((5 * u - 1) + 1) * ((5 * v - 1) + 1) := by rw [hu', hv']; ring
      _ = (5 * u - 1) * (5 * v - 1) + (5 * u - 1) + (5 * v - 1) + 1 := by ring
      _ = _ := by rw [h]
  omega

lemma identity_of_factorization {n u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : (5 * u - 1) * (5 * v - 1) = 5 * n + 1) :
    5 * (u * v) * (n * u) * (n * v) =
      n * ((n * u) * (n * v) + (u * v) * (n * v) + (u * v) * (n * u)) := by
  calc
    5 * (u * v) * (n * u) * (n * v) = (n ^ 2 * u * v) * (5 * (u * v)) := by ring
    _ = (n ^ 2 * u * v) * (n + u + v) := by rw [sum_of_factorization hu hv h]
    _ = _ := by ring

lemma decomposition_of_factorization {n u v : ℕ} (hn : 0 < n) (hu : 0 < u) (hv : 0 < v)
    (h : (5 * u - 1) * (5 * v - 1) = 5 * n + 1) : HasSierpinskiDecomposition n :=
  OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity
    hn (Nat.mul_pos hu hv) (Nat.mul_pos hn hu) (Nat.mul_pos hn hv)
    (identity_of_factorization hu hv h)

lemma decomposition_of_divisor {n d : ℕ} (hn : 0 < n) (hd : d ∣ 5 * n + 1)
    (hd5 : d % 5 = 4) : HasSierpinskiDecomposition n := by
  obtain ⟨e, he⟩ := hd
  have hm : (4 * (e % 5)) % 5 = 1 := by
    rw [← hd5, ← Nat.mul_mod, ← he]
    omega
  have he5 : e % 5 = 4 := by omega
  apply decomposition_of_factorization (u := d / 5 + 1) (v := e / 5 + 1)
    hn (by omega) (by omega)
  have hd' : 5 * (d / 5 + 1) - 1 = d := by omega
  have he' : 5 * (e / 5 + 1) - 1 = e := by omega
  rw [hd', he', ← he]

/-- For n = 29*k + 23 the denominators are 6*(k+1), 6*n, and n*(k+1). -/
lemma progression_twenty_nine_twenty_three (k : ℕ) :
    HasSierpinskiDecomposition (29 * k + 23) := by
  apply decomposition_of_factorization (u := 6) (v := k + 1)
    (by positivity) (by decide) (by positivity)
  omega

lemma certificate_19801 :
    (5 : ℚ) / 19801 = 1 / 3990 + 1 / 693035 + 1 / 2257314 := by
  norm_num

lemma six_times_quotient {p : ℕ} (h180 : p % 180 = 1) :
    5 * p + 1 = 6 * ((5 * p + 1) / 6) := by omega

lemma quotient_mod_five {p : ℕ} (h180 : p % 180 = 1) :
    ((5 * p + 1) / 6) % 5 = 1 := by
  have h := six_times_quotient h180
  omega

/-- Take x = (p + 9) / 5. A divisor of (p*x)^2 that is 7 modulo 9 supplies the two remaining denominators. -/
lemma decomposition_of_second_denominator (p : ℕ) (h180 : p % 180 = 1)
    (hdiv : ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) :
    HasSierpinskiDecomposition p := by
  let x := (p + 9) / 5
  let B := p * x
  have hp : 0 < p := by omega
  have hx : 5 * x = p + 9 := by
    dsimp [x]
    omega
  have hxpos : 0 < x := by omega
  have hp9 : p % 9 = 1 := by omega
  have hx9 : x % 9 = 2 := by
    have hxform : x = 36 * (p / 180) + 2 := by omega
    omega
  have hB9 : B % 9 = 2 := by
    change (p * x) % 9 = 2
    rw [Nat.mul_mod, hp9, hx9]
  obtain ⟨d, hd, hd9⟩ := hdiv
  change d ∣ B ^ 2 at hd
  obtain ⟨e, hde⟩ := hd
  have hres : (7 * (e % 9)) % 9 = 4 := by
    calc
      (7 * (e % 9)) % 9 = (d * e) % 9 := by
        symm
        rw [Nat.mul_mod, hd9]
      _ = (B ^ 2) % 9 := by rw [hde]
      _ = 4 := by rw [pow_two, Nat.mul_mod, hB9]
  have he9 : e % 9 = 7 := by
    have residues : ∀ r : Fin 9, (7 * r.val) % 9 = 4 → r.val = 7 := by decide
    exact residues ⟨e % 9, Nat.mod_lt _ (by decide)⟩ hres
  let y := (B + d) / 9
  let z := (B + e) / 9
  have hy : 9 * y = B + d := by
    dsimp [y]
    omega
  have hz : 9 * z = B + e := by
    dsimp [z]
    omega
  have hypos : 0 < y := by omega
  have hzpos : 0 < z := by omega
  -- Expand the shifted factorization using 9*y = B+d and 9*z = B+e.
  have hscaled : 9 * (9 * y * z) = 9 * (B * z + B * y) := by
    calc
      9 * (9 * y * z) = (9 * y) * (9 * z) := by ring
      _ = (B + d) * (B + e) := by rw [hy, hz]
      _ = B * d + B * e + B ^ 2 + d * e := by ring
      _ = B * ((B + d) + (B + e)) := by rw [← hde]; ring
      _ = 9 * (B * z + B * y) := by rw [← hy, ← hz]; ring
  have hsplit : 9 * y * z = B * z + B * y := by omega
  apply OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity
    (n := p) (x := x) (y := y) (z := z) hp hxpos hypos hzpos
  calc
    5 * x * y * z = (p + 9) * y * z := by rw [hx]
    _ = p * (y * z) + 9 * y * z := by ring
    _ = p * (y * z + x * z + x * y) := by rw [hsplit]; dsimp [B]; ring

lemma decomposition_of_scaled_identity {n a b k : ℕ}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (h : 5 * a * b * k = n + a + b) : HasSierpinskiDecomposition n := by
  apply OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity
    (x := a * b * k) (y := n * b * k) (z := n * a * k)
    hn (by positivity) (by positivity) (by positivity)
  calc
    5 * (a * b * k) * (n * b * k) * (n * a * k) =
        (n ^ 2 * a * b * k ^ 2) * (5 * a * b * k) := by ring
    _ = (n ^ 2 * a * b * k ^ 2) * (n + a + b) := by rw [h]
    _ = _ := by ring

/-- A divisor d of n+a with d+1 divisible by 5*a supplies b and k. -/
lemma decomposition_of_shifted_divisor {n a d : ℕ} (hn : 0 < n) (ha : 0 < a)
    (hd : d ∣ n + a) (hda : 5 * a ∣ d + 1) : HasSierpinskiDecomposition n := by
  obtain ⟨b, hb⟩ := hd
  obtain ⟨k, hk⟩ := hda
  have hbpos : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hbzero
    have hzero : n + a = 0 := by simpa [hbzero] using hb
    omega
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hkzero
    have hzero : d + 1 = 0 := by simpa [hkzero] using hk
    omega
  apply decomposition_of_scaled_identity hn ha hbpos hkpos
  calc
    5 * a * b * k = (5 * a * k) * b := by ring
    _ = (d + 1) * b := by rw [← hk]
    _ = d * b + b := by ring
    _ = n + a + b := by rw [← hb]

lemma progression_four_forty_four_twenty_one (t : ℕ) :
    HasSierpinskiDecomposition (440 * t + 421) := by
  apply decomposition_of_scaled_identity (a := 8) (b := 11) (k := t + 1)
    (by positivity) (by decide) (by decide) (by positivity)
  ring

lemma certificate_22861 :
    (5 : ℚ) / 22861 = 1 / 4576 + 1 / 13076492 + 1 / 9510176 := by
  norm_num

-- The prime quotient is automatically 1 modulo 5.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →
    (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →
    (¬ ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) →
    (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) →
    ((5 * p + 1) / 6).Prime → HasSierpinskiDecomposition p

-- Here the quotient is greater than 1 by the lower bound on p.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →
    (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →
    (¬ ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) →
    (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) →
    ¬ ((5 * p + 1) / 6).Prime →
    (∀ q : ℕ, q.Prime → q ∣ (5 * p + 1) / 6 → q % 5 = 1) →
    HasSierpinskiDecomposition p
end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1
end

-- BEGIN SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H1.R1
section

-- Reduction SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H1.R1 of step SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H1
-- Credit: @rickmanelius
-- Uses decomposition_of_identity from the reduction R1 of the conjecture.

/-!
# Sierpiński's `5 / p`, step H1: the classes of `p` modulo `7`

The step asks for `5 / p = 1 / x + 1 / y + 1 / z` for a prime `p ≡ 1 (mod 180)`, `p > 18001`,
under four hypotheses that rule out the decompositions found so far, and with `(5 p + 1) / 6`
prime. Every residue of `p` modulo `7` except `1` is settled below, with no hypothesis.

* `p ≡ 2 (mod 7)`: a new decomposition. Here `x = (p + 14) / 5 = 3 w` is an integer and
  `5 / p - 1 / x = 14 / (p x)`. Since `p ≡ w ≡ 9 (mod 14)`, `14` divides `p w + 3`, so `14`
  divides both `p x + 9 = 3 (p w + 3)` and `p x + (p w) ^ 2 = p w (p w + 3)`. With
  `14 y = p x + 9` and `14 z = p x + (p w) ^ 2` the product `(14 y - p x) (14 z - p x)` is
  `(p x) ^ 2`, which gives `14 / (p x) = 1 / y + 1 / z` (`decomposition_of_split`,
  `class_two_mod_seven`).
* `p ≡ 3 (mod 7)`: `7` divides `(p + 4) / 5`, and `7 ≡ 3 (mod 4)`, against the divisor
  hypothesis on `(p + 4) / 5`.
* `p ≡ 4 (mod 7)`: `14` divides `p + 3` and `15` divides `14 + 1`, against the shifted divisor
  hypothesis with `a = 3`, `d = 14`.
* `p ≡ 5 (mod 7)`: `7` divides `(p + 9) / 5`, so `d = 7` divides `(p (p + 9) / 5) ^ 2` with
  `d ≡ 7 (mod 9)`, against the second-denominator hypothesis.
* `p ≡ 6 (mod 7)`: `14` divides `p + 1` and `5` divides `14 + 1` (`a = 1`, `d = 14`).
* `p ≡ 0 (mod 7)` is impossible for a prime above `7`.

What is left is `p ≡ 1 (mod 7)`, split by the residue of `p` modulo `13`:

* `H1`: the step for `p ≡ 1 (mod 7)` and `p ≡ 1 (mod 13)`, so `p ≡ 1 (mod 16380)`;
* `H2`: the step for `p ≡ 1 (mod 7)` and `p ≢ 1 (mod 13)`.

A computer search suggests that each class of `H2` has a simple family of the same kind (a
second denominator `x = (p + m) / 5` with a divisor of `(p x) ^ 2` in a fixed class, or a shifted
divisor), so `H2` looks like the easier half; `H1` keeps the class `1` modulo `7` and `13`.
-/

open SierpinskiEgyptianFractionConjecture

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H1_R1

/-- The step for the primes `p ≡ 1 (mod 7)` with `p ≡ 1 (mod 13)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →
    (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →
    (¬ ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) →
    (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) →
    ((5 * p + 1) / 6).Prime → p % 7 = 1 → p % 13 = 1 → HasSierpinskiDecomposition p

/-- The step for the primes `p ≡ 1 (mod 7)` with `p ≢ 1 (mod 13)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →
    (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →
    (¬ ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) →
    (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) →
    ((5 * p + 1) / 6).Prime → p % 7 = 1 → p % 13 ≠ 1 → HasSierpinskiDecomposition p

/-- If `5 x = p + m`, `d e = (p x) ^ 2`, and `m` divides `p x + d` and `p x + e`, then
`5 / p = 1 / x + 1 / y + 1 / z` with `m y = p x + d` and `m z = p x + e`. -/
lemma decomposition_of_split {p x m d e : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hx : 5 * x = p + m) (hde : d * e = (p * x) ^ 2)
    (hd : m ∣ p * x + d) (he : m ∣ p * x + e) : HasSierpinskiDecomposition p := by
  obtain ⟨y, hy⟩ := hd
  obtain ⟨z, hz⟩ := he
  have hxpos : 0 < x := by omega
  have hN : 0 < p * x := Nat.mul_pos hp hxpos
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · exfalso
      rw [h, mul_zero] at hy
      exact absurd hy (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le hN (Nat.le_add_right _ _)))
    · exact h
  have hzpos : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h | h
    · exfalso
      rw [h, mul_zero] at hz
      exact absurd hz (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le hN (Nat.le_add_right _ _)))
    · exact h
  have h1 : m * (m * (y * z)) = m * (p * x * (y + z)) := by
    calc m * (m * (y * z)) = (m * y) * (m * z) := by ring
      _ = (p * x + d) * (p * x + e) := by rw [hy, hz]
      _ = p * x * (p * x) + p * x * d + p * x * e + d * e := by ring
      _ = p * x * ((p * x + d) + (p * x + e)) := by rw [hde]; ring
      _ = p * x * (m * y + m * z) := by rw [hy, hz]
      _ = m * (p * x * (y + z)) := by ring
  have h2 : m * (y * z) = p * x * (y + z) := Nat.eq_of_mul_eq_mul_left hm h1
  apply OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity
    hp hxpos hypos hzpos
  calc 5 * x * y * z = (5 * x) * (y * z) := by ring
    _ = (p + m) * (y * z) := by rw [hx]
    _ = p * (y * z) + m * (y * z) := by ring
    _ = p * (y * z) + p * x * (y + z) := by rw [h2]
    _ = p * (y * z + x * z + x * y) := by ring

/-- For `p ≡ 1 (mod 180)` and `p ≡ 2 (mod 7)`: `x = (p + 14) / 5`, `d = 9`. -/
lemma class_two_mod_seven (p : ℕ) (hp : 0 < p) (h180 : p % 180 = 1) (h7 : p % 7 = 2) :
    HasSierpinskiDecomposition p := by
  obtain ⟨w, hw⟩ : ∃ w, w = (p + 14) / 15 := ⟨_, rfl⟩
  have hx : 5 * (3 * w) = p + 14 := by omega
  have hkey : 14 ∣ p * w + 3 := by
    obtain ⟨a, ha⟩ : ∃ a, p = 14 * a + 9 := ⟨p / 14, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, w = 14 * b + 9 := ⟨w / 14, by omega⟩
    exact ⟨14 * a * b + 9 * a + 9 * b + 6, by rw [ha, hb]; ring⟩
  apply decomposition_of_split (x := 3 * w) (m := 14) (d := 9) (e := (p * w) ^ 2) hp
    (by norm_num) hx
  · ring
  · have e1 : p * (3 * w) + 9 = 3 * (p * w + 3) := by ring
    rw [e1]
    exact Dvd.dvd.mul_left hkey 3
  · have e2 : p * (3 * w) + (p * w) ^ 2 = p * w * (p * w + 3) := by ring
    rw [e2]
    exact Dvd.dvd.mul_left hkey (p * w)
end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H1_R1
end
-- STEP SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H1.R1.H2
example : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H1.R1.H2
-- END SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H1.R1

-- BEGIN SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H2.R1
section

-- Reduction SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H2.R1 of step SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H2
-- Credit: @rickmanelius
-- Uses decomposition_of_identity from the reduction R1 of the conjecture.

/-!
# Sierpiński's `5 / p`, step H2: the classes of `p` modulo `7`

The step asks for `5 / p = 1 / x + 1 / y + 1 / z` for a prime `p ≡ 1 (mod 180)`, `p > 18001`,
under four hypotheses that rule out the decompositions found so far, and with `(5 p + 1) / 6`
composite with every prime factor `≡ 1 (mod 5)`. Every residue of `p` modulo `7` except `1` is
settled below, with no hypothesis; none of the arguments uses `(5 p + 1) / 6`.

* `p ≡ 2 (mod 7)`: a new decomposition. Here `x = (p + 14) / 5 = 3 w` is an integer and
  `5 / p - 1 / x = 14 / (p x)`. Since `p ≡ w ≡ 9 (mod 14)`, `14` divides `p w + 3`, so `14`
  divides both `p x + 9 = 3 (p w + 3)` and `p x + (p w) ^ 2 = p w (p w + 3)`. With
  `14 y = p x + 9` and `14 z = p x + (p w) ^ 2` the product `(14 y - p x) (14 z - p x)` is
  `(p x) ^ 2`, which gives `14 / (p x) = 1 / y + 1 / z` (`decomposition_of_split`,
  `class_two_mod_seven`).
* `p ≡ 3 (mod 7)`: `7` divides `(p + 4) / 5`, and `7 ≡ 3 (mod 4)`, against the divisor
  hypothesis on `(p + 4) / 5`.
* `p ≡ 4 (mod 7)`: `14` divides `p + 3` and `15` divides `14 + 1`, against the shifted divisor
  hypothesis with `a = 3`, `d = 14`.
* `p ≡ 5 (mod 7)`: `7` divides `(p + 9) / 5`, so `d = 7` divides `(p (p + 9) / 5) ^ 2` with
  `d ≡ 7 (mod 9)`, against the second-denominator hypothesis.
* `p ≡ 6 (mod 7)`: `14` divides `p + 1` and `5` divides `14 + 1` (`a = 1`, `d = 14`).
* `p ≡ 0 (mod 7)` is impossible for a prime above `7`.

What is left is `p ≡ 1 (mod 7)`, split by the residue of `p` modulo `13`:

* `H1`: the step for `p ≡ 1 (mod 7)` and `p ≡ 1 (mod 13)`, so `p ≡ 1 (mod 16380)`;
* `H2`: the step for `p ≡ 1 (mod 7)` and `p ≢ 1 (mod 13)`.

A computer search suggests that each class of `H2` has a simple family of the same kind (a
second denominator `x = (p + m) / 5` with a divisor of `(p x) ^ 2` in a fixed class, or a shifted
divisor), so `H2` looks like the easier half; `H1` keeps the class `1` modulo `7` and `13`.
The sibling step H1 of the same reduction has the same split in its reduction R1.
-/

open SierpinskiEgyptianFractionConjecture

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1

/-- The step for the primes `p ≡ 1 (mod 7)` with `p ≡ 1 (mod 13)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →
    (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →
    (¬ ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) →
    (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) →
    ¬ ((5 * p + 1) / 6).Prime →
    (∀ q : ℕ, q.Prime → q ∣ (5 * p + 1) / 6 → q % 5 = 1) →
    p % 7 = 1 → p % 13 = 1 → HasSierpinskiDecomposition p

/-- The step for the primes `p ≡ 1 (mod 7)` with `p ≢ 1 (mod 13)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →
    (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →
    (¬ ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) →
    (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) →
    ¬ ((5 * p + 1) / 6).Prime →
    (∀ q : ℕ, q.Prime → q ∣ (5 * p + 1) / 6 → q % 5 = 1) →
    p % 7 = 1 → p % 13 ≠ 1 → HasSierpinskiDecomposition p

/-- If `5 x = p + m`, `d e = (p x) ^ 2`, and `m` divides `p x + d` and `p x + e`, then
`5 / p = 1 / x + 1 / y + 1 / z` with `m y = p x + d` and `m z = p x + e`. -/
lemma decomposition_of_split {p x m d e : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hx : 5 * x = p + m) (hde : d * e = (p * x) ^ 2)
    (hd : m ∣ p * x + d) (he : m ∣ p * x + e) : HasSierpinskiDecomposition p := by
  obtain ⟨y, hy⟩ := hd
  obtain ⟨z, hz⟩ := he
  have hxpos : 0 < x := by omega
  have hN : 0 < p * x := Nat.mul_pos hp hxpos
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · exfalso
      rw [h, mul_zero] at hy
      exact absurd hy (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le hN (Nat.le_add_right _ _)))
    · exact h
  have hzpos : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h | h
    · exfalso
      rw [h, mul_zero] at hz
      exact absurd hz (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le hN (Nat.le_add_right _ _)))
    · exact h
  have h1 : m * (m * (y * z)) = m * (p * x * (y + z)) := by
    calc m * (m * (y * z)) = (m * y) * (m * z) := by ring
      _ = (p * x + d) * (p * x + e) := by rw [hy, hz]
      _ = p * x * (p * x) + p * x * d + p * x * e + d * e := by ring
      _ = p * x * ((p * x + d) + (p * x + e)) := by rw [hde]; ring
      _ = p * x * (m * y + m * z) := by rw [hy, hz]
      _ = m * (p * x * (y + z)) := by ring
  have h2 : m * (y * z) = p * x * (y + z) := Nat.eq_of_mul_eq_mul_left hm h1
  apply OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity
    hp hxpos hypos hzpos
  calc 5 * x * y * z = (5 * x) * (y * z) := by ring
    _ = (p + m) * (y * z) := by rw [hx]
    _ = p * (y * z) + m * (y * z) := by ring
    _ = p * (y * z) + p * x * (y + z) := by rw [h2]
    _ = p * (y * z + x * z + x * y) := by ring

/-- For `p ≡ 1 (mod 180)` and `p ≡ 2 (mod 7)`: `x = (p + 14) / 5`, `d = 9`. -/
lemma class_two_mod_seven (p : ℕ) (hp : 0 < p) (h180 : p % 180 = 1) (h7 : p % 7 = 2) :
    HasSierpinskiDecomposition p := by
  obtain ⟨w, hw⟩ : ∃ w, w = (p + 14) / 15 := ⟨_, rfl⟩
  have hx : 5 * (3 * w) = p + 14 := by omega
  have hkey : 14 ∣ p * w + 3 := by
    obtain ⟨a, ha⟩ : ∃ a, p = 14 * a + 9 := ⟨p / 14, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, w = 14 * b + 9 := ⟨w / 14, by omega⟩
    exact ⟨14 * a * b + 9 * a + 9 * b + 6, by rw [ha, hb]; ring⟩
  apply decomposition_of_split (x := 3 * w) (m := 14) (d := 9) (e := (p * w) ^ 2) hp
    (by norm_num) hx
  · ring
  · have e1 : p * (3 * w) + 9 = 3 * (p * w + 3) := by ring
    rw [e1]
    exact Dvd.dvd.mul_left hkey 3
  · have e2 : p * (3 * w) + (p * w) ^ 2 = p * w * (p * w + 3) := by ring
    rw [e2]
    exact Dvd.dvd.mul_left hkey (p * w)
end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1
end
-- STEP SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H2.R1.H2
example : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H2.R1.H2
-- END SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H2.R1

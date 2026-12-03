import Mathlib
import FormalConjectures.ErdosProblems.«626»
import FormalConjectures.ErdosProblems.«629»
import FormalConjectures.ErdosProblems.«640»
import FormalConjectures.ErdosProblems.«642»
import FormalConjectures.ErdosProblems.«643»
import Mathlib.Data.List.Sym
set_option maxHeartbeats 40000

-- ANC R Erdos626.erdos_626.variants.h_even_conjecture.R1
section

/-! For even m, Erdős expected the exponent of the largest chromatic number h^(m)(n) of a graph
on n vertices with girth greater than m to lie between 2/(m+2) and 2/m. The upper half is known:
girth greater than m implies girth greater than m - 1, and for the odd number m - 1 the bound of
Erdős (the catalogue's solved variant Erdos626.erdos_626.variants.h_upper_odd) gives the
exponent 2/m. The lower half is the open part; Erdős could not prove it even for m = 4. -/

namespace OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R1

open Filter

/-- The known upper half: h^(m)(n) <= n^(2/m + eps) for even m. -/
def H1 : Prop :=
  ∀ m : ℕ, Even m → 2 ≤ m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (Erdos626.h m n : ℝ) ≤ (n : ℝ) ^ (2 / (m : ℝ) + ε)

/-- The open lower half: n^(2/(m+2) - eps) <= h^(m)(n) for even m. -/
def H2 : Prop :=
  ∀ m : ℕ, Even m → 2 ≤ m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ (2 / ((m : ℝ) + 2) - ε) ≤ (Erdos626.h m n : ℝ)
end OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R1
end

-- BEGIN Erdos626.erdos_626.variants.h_even_conjecture.R1.H2.R1
section

-- Reduction Erdos626.erdos_626.variants.h_even_conjecture.R1.H2.R1 of step Erdos626.erdos_626.variants.h_even_conjecture.R1.H2
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-! Let h^(m)(n) be the largest chromatic number of a graph on n vertices with girth greater
than m. The parent step is the lower bound n^(2/(m+2) - eps) <= h^(m)(n) for even m >= 2.
For m = 2 it is proved below, since h^(2)(n) = n. For m = 4 it says that some graphs of girth at
least 5 have chromatic number n^(1/3 - o(1)). This follows from the lower bound method for
r(C_4, K_t) of Spencer (1977) and Krivelevich (1995), run for the family of C_3 and C_4: delete
a maximal edge-disjoint family of short cycles from a random graph with edge probability
c n^(-2/3); the independence number stays below C n^(2/3) log n. The case of even m >= 6 is the
open part. The first case m = 6 asks for graphs of girth at least 7 with chromatic number
n^(1/4 - o(1)); the random graph method gives only n^(1/5 - o(1)). -/

namespace OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R1_H2_R1

open Filter Topology

/-- The lower bound for girth at least 5: n^(1/3 - eps) <= h^(4)(n). -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (Erdos626.h 4 n : ℝ)

/-- The open lower bound for even m >= 6: n^(2/(m+2) - eps) <= h^(m)(n). -/
def H2 : Prop :=
  ∀ m : ℕ, Even m → 6 ≤ m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ (2 / ((m : ℝ) + 2) - ε) ≤ (Erdos626.h m n : ℝ)
end OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R1_H2_R1
end
-- STEP Erdos626.erdos_626.variants.h_even_conjecture.R1.H2.R1.H1
example : OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos626.erdos_626.variants.h_even_conjecture.R1.H2.R1.H1
-- END Erdos626.erdos_626.variants.h_even_conjecture.R1.H2.R1

-- BEGIN Erdos626.erdos_626.variants.h_odd_conjecture.R1
section

-- Reduction Erdos626.erdos_626.variants.h_odd_conjecture.R1 of the odd case of Erdős Problem 626
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! For odd m, Erdős conjectured that the largest chromatic number h^(m)(n) of a graph on n
vertices with girth greater than m is n^(2/(m+1) + o(1)). The upper bound is his theorem of 1959
(the catalogue's solved variant Erdos626.erdos_626.variants.h_upper_odd). For m = 1 the girth
condition is empty and h^(1)(n) = n; this case is proved below. For m = 3 the lower bound is known:
there are triangle-free graphs on n vertices with independence number at most C sqrt(n) log n
(Erdős 1961; Kim 1995 gives the sharp order). The lower bound for odd m >= 5 is the open part. -/

namespace OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1

open Filter Topology

/-- The known upper bound: h^(m)(n) <= n^(2/(m+1) + eps) for odd m. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (Erdos626.h m n : ℝ) ≤ (n : ℝ) ^ (2 / ((m : ℝ) + 1) + ε)

/-- The open lower bound: n^(2/(m+1) - eps) <= h^(m)(n) for odd m >= 5. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 5 ≤ m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ (2 / ((m : ℝ) + 1) - ε) ≤ (Erdos626.h m n : ℝ)

/-- The known lower bound for triangle-free graphs: n^(1/2 - eps) <= h^(3)(n). -/
def H3 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (Erdos626.h 3 n : ℝ)
end OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1
end
-- STEP Erdos626.erdos_626.variants.h_odd_conjecture.R1.H1
example : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1.H1 := by
  unfold OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos626.erdos_626.variants.h_odd_conjecture.R1.H1
-- STEP Erdos626.erdos_626.variants.h_odd_conjecture.R1.H3
example : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1.H3 := by
  unfold OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos626.erdos_626.variants.h_odd_conjecture.R1.H3
-- END Erdos626.erdos_626.variants.h_odd_conjecture.R1

-- BEGIN Erdos629.erdos_629.variants.n_three.R1
section

-- Reduction Erdos629.erdos_629.variants.n_three.R1 of n(3) = 14
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `n(3) = 14`, split into its two inequalities

`n(k)` is the least number of vertices of a bipartite graph whose list chromatic number exceeds `k`.
Hanson, MacGillivray and Toft proved `n(3) = 14` by establishing two separate facts.

* `H1` is the upper bound: there is a bipartite graph on `14` vertices whose list chromatic number
  is greater than `3`.  This is a construction, checked on one explicit graph.
* `H2` is the lower bound: no bipartite graph on at most `13` vertices has list chromatic number
  greater than `3`.  This is the exhaustive part of the argument.

The two halves are of different natures (one witness versus a statement about all small graphs), and
together they pin down the value.
-/

namespace OMA.R_Erdos629_erdos_629_variants_n_three_R1

/-- The upper bound: a bipartite graph on `14` vertices with list chromatic number exceeding `3`
exists. -/
def H1 : Prop :=
  Erdos629.n 3 ≤ 14

/-- The lower bound: every bipartite graph with list chromatic number exceeding `3` has at least
`14` vertices. -/
def H2 : Prop :=
  14 ≤ Erdos629.n 3
end OMA.R_Erdos629_erdos_629_variants_n_three_R1
end
-- STEP Erdos629.erdos_629.variants.n_three.R1.H1
example : OMA.R_Erdos629_erdos_629_variants_n_three_R1.H1 := by
  unfold OMA.R_Erdos629_erdos_629_variants_n_three_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos629.erdos_629.variants.n_three.R1.H1
-- STEP Erdos629.erdos_629.variants.n_three.R1.H2
example : OMA.R_Erdos629_erdos_629_variants_n_three_R1.H2 := by
  unfold OMA.R_Erdos629_erdos_629_variants_n_three_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos629.erdos_629.variants.n_three.R1.H2
-- END Erdos629.erdos_629.variants.n_three.R1

-- BEGIN Erdos640.erdos_640.R1
section

open SimpleGraph

namespace OMA.R_Erdos640_erdos_640_R1
theorem colorable_of_layers {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (h : ∀ (r : V) (d : ℕ),
      (G.induce {v | G.Reachable r v ∧ G.dist r v = d}).Colorable m) :
    G.Colorable (2 * m) := by
  classical
  apply SimpleGraph.colorable_iff_forall_connectedComponent.mpr
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h r =>
    let S := (G.connectedComponentMk r).supp
    let C (d : ℕ) := (h r d).some
    let reach (v : S) : G.Reachable r v.val := by
      exact ConnectedComponent.eq.mp v.property.symm
    let color (v : S) : Fin 2 × Fin m :=
      (⟨G.dist r v.val % 2, Nat.mod_lt _ (by decide)⟩,
        C (G.dist r v.val) ⟨v.val, reach v, rfl⟩)
    let col : ((G.connectedComponentMk r).toSimpleGraph).Coloring (Fin 2 × Fin m) :=
      Coloring.mk color (by
        intro v w hvw heq
        have adj : G.Adj v.val w.val := hvw
        have hmod : G.dist r v.val % 2 = G.dist r w.val % 2 :=
          congrArg (fun x : Fin 2 × Fin m => x.1.val) heq
        have hd : G.dist r v.val = G.dist r w.val := by
          rcases (adj.diff_dist_adj (u := r)) with h' | h' | h' <;> omega
        have hne := (C (G.dist r v.val)).valid
          (show (G.induce {x | G.Reachable r x ∧ G.dist r x = G.dist r v.val}).Adj
            ⟨v.val, reach v, rfl⟩ ⟨w.val, reach w, hd.symm⟩ from adj)
        have recolor_eq (d e : ℕ) (he : d = e) (x : V)
            (hr : G.Reachable r x) (hxd : G.dist r x = d) :
            C d ⟨x,hr,hxd⟩ = C e ⟨x,hr,hxd.trans he⟩ := by
          subst e
          rfl
        exact hne ((congrArg Prod.snd heq).trans
          (recolor_eq _ _ hd.symm w.val (reach w) rfl)))
    simpa using col.colorable

theorem exists_high_layer {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (h : ((2 * m + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber) :
    ∃ (r : V) (d : ℕ),
      (((m+1 : ℕ) : ℕ∞) ≤
      (G.induce {v | G.Reachable r v ∧ G.dist r v = d}).chromaticNumber) := by
  classical
  by_contra! hn
  have hc : G.Colorable (2*m) := colorable_of_layers G m (fun r d => by
    apply chromaticNumber_le_iff_colorable.mp
    exact Order.le_of_lt_add_one (by simpa using hn r d))
  have h' := le_trans h hc.chromaticNumber_le
  norm_cast at h'
  omega


/-- Path analogue of the Erdős-Hajnal conjecture, without the odd-cycle constraint.
The vertex span includes all ambient edges, not just the edges traversed by the path. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ N : ℕ, ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    (N : ℕ∞) ≤ G.chromaticNumber →
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      (k : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

/-- The local BFS-level closure lemma: a (k+1)-rich path lying in a single level
can be shortened if necessary and joined through lower BFS levels to obtain a k-rich odd cycle. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (r : V) (d m : ℕ),
    let S := G.induce {x | G.Reachable r x ∧ G.dist r x = d}
    (∃ u v, ∃ p : S.Walk u v, p.IsPath ∧
      ((m+2 : ℕ) : ℕ∞) ≤ (S.induce {x | x ∈ p.support}).chromaticNumber) →
    Erdos640.HasHighChromaticOddCycle G (m+1)
end OMA.R_Erdos640_erdos_640_R1
end
-- STEP Erdos640.erdos_640.R1.H2
example : OMA.R_Erdos640_erdos_640_R1.H2 := by
  unfold OMA.R_Erdos640_erdos_640_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos640.erdos_640.R1.H2
-- END Erdos640.erdos_640.R1

-- BEGIN Erdos642.erdos_642.R1
section

-- Credit: @PetrouilFan

/-!
Reduction of Erdos642.erdos_642 (Erdos problem 642: is the maximal edge count
f(n) of a graph on n vertices in which every cycle has more vertices than chords
linearly bounded?).

H1 is the genuinely open combinatorial core: a uniform constant C bounding the
edge count of every admissible finite graph linearly in its vertex count.

H2 is the upstream-proved transfer lemma `Erdos642.isBigO_iff_uniform_edge_bound`
(backward direction, category API, full proof in the FormalConjectures module):
a uniform linear edge bound implies the asymptotic statement f(n) = O(n).

The main theorem applies the proved transfer direction to the open core. Neither
hypothesis mentions the target, main, or each other.
-/

open Filter Asymptotics

namespace OMA.R_Erdos642_erdos_642_R1

/-- Genuinely open core: a uniform linear bound on admissible finite graphs. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    Erdos642.CyclesHaveMoreVerticesThanChords G → (G.edgeSet.ncard : ℝ) ≤ C * n

/-- Upstream-proved transfer direction of isBigO_iff_uniform_edge_bound. -/
def H2 : Prop :=
  ∀ C : ℝ,
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      Erdos642.CyclesHaveMoreVerticesThanChords G → (G.edgeSet.ncard : ℝ) ≤ C * n) →
    ((fun n : ℕ => (Erdos642.maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)))
end OMA.R_Erdos642_erdos_642_R1
end
-- STEP Erdos642.erdos_642.R1.H2
example : OMA.R_Erdos642_erdos_642_R1.H2 := by
  unfold OMA.R_Erdos642_erdos_642_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos642.erdos_642.R1.H2
-- END Erdos642.erdos_642.R1

-- BEGIN Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.R1
section

/-! The regular-expander reduction for the upper bound on Erdős Problem 642. -/

namespace Erdos642

open SimpleGraph

variable {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}

theorem isChord_map (f : H →g G) (hf : Function.Injective f)
    {u v : V} (c : H.Walk u v) (e : Sym2 V) :
    c.IsChord e → (c.map f).IsChord (Sym2.map f e) := by
  refine Sym2.inductionOn e ?_
  intro a b he
  obtain ⟨hab, hn, ha, hb⟩ := Walk.isChord_sym2Mk.mp he
  rw [Sym2.map_mk, Walk.isChord_sym2Mk]
  refine ⟨f.map_adj hab, ?_, ?_, ?_⟩
  · rw [Walk.edges_map]
    intro hedges
    obtain ⟨e', he', heq⟩ := List.mem_map.mp hedges
    have heq' : e' = s(a, b) := Sym2.map.injective hf (heq.trans (Sym2.map_mk f a b).symm)
    exact hn (heq' ▸ he')
  · rw [Walk.support_map]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  · rw [Walk.support_map]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩

private theorem finite_chords {u v : W} (c : G.Walk u v) :
    {e : Sym2 W | c.IsChord e}.Finite := by
  refine c.support.sym2.finite_toSet.subset ?_
  intro e
  refine Sym2.inductionOn e ?_
  intro a b he
  obtain ⟨_, _, ha, hb⟩ := Walk.isChord_sym2Mk.mp he
  exact List.mk_mem_sym2 ha hb

theorem cyclesHaveMoreVerticesThanChords_of_injective_hom
    (f : H →g G) (hf : Function.Injective f)
    (hG : CyclesHaveMoreVerticesThanChords G) : CyclesHaveMoreVerticesThanChords H := by
  intro v c hc
  have hcard : {e : Sym2 V | c.IsChord e}.ncard ≤
      {e : Sym2 W | (c.map f).IsChord e}.ncard :=
    Set.ncard_le_ncard_of_injOn (Sym2.map f) (isChord_map f hf c)
      (Sym2.map.injective hf).injOn (finite_chords (c.map f))
  have hlt := hG (f v) (c.map f) (hc.map hf)
  rw [Walk.length_map] at hlt
  exact hcard.trans_lt hlt

end Erdos642

namespace OMA.R_Erdos642_erdos_642_variants_upper_bound_n_log_pow_eight_R1

open Filter Asymptotics

/-- The almost-regular bipartite expander extracted in DMMS24, Lemma 2.4. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    Real.log n ^ 2 ≤ 2 * (G.edgeSet.ncard : ℝ) / n →
      ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ ∃ H : SimpleGraph (Fin m), ∃ f : H →g G,
        Function.Injective f ∧ H.IsBipartite ∧
        (∀ u v : Fin m, (H.neighborSet u).ncard ≤ 100 * (H.neighborSet v).ncard) ∧
        (2 * (G.edgeSet.ncard : ℝ) / n) / (600 * Real.log n) ≤
          2 * (H.edgeSet.ncard : ℝ) / m ∧
        (∀ S : Finset (Fin m), 2 * S.card ≤ m →
          (1 / (10 * Real.log n)) * (2 * (H.edgeSet.ncard : ℝ) / m) * S.card ≤
            ({e ∈ H.edgeSet | ∃ u v : Fin m, u ∈ S ∧ v ∉ S ∧ e = s(u, v)}.ncard : ℝ))

/-- The random-walk argument in DMMS24, Section 3, restricted to the extracted graphs. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ n → ∀ H : SimpleGraph (Fin m),
    H.IsBipartite →
    (∀ u v : Fin m, (H.neighborSet u).ncard ≤ 100 * (H.neighborSet v).ncard) →
    Real.log n ^ 7 / 600 ≤ 2 * (H.edgeSet.ncard : ℝ) / m →
    (∀ S : Finset (Fin m), 2 * S.card ≤ m →
      (1 / (10 * Real.log n)) * (2 * (H.edgeSet.ncard : ℝ) / m) * S.card ≤
        ({e ∈ H.edgeSet | ∃ u v : Fin m, u ∈ S ∧ v ∉ S ∧ e = s(u, v)}.ncard : ℝ)) →
    ¬ Erdos642.CyclesHaveMoreVerticesThanChords H
end OMA.R_Erdos642_erdos_642_variants_upper_bound_n_log_pow_eight_R1
end
-- STEP Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.R1.H1
example : OMA.R_Erdos642_erdos_642_variants_upper_bound_n_log_pow_eight_R1.H1 := by
  unfold OMA.R_Erdos642_erdos_642_variants_upper_bound_n_log_pow_eight_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.R1.H1
-- STEP Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.R1.H2
example : OMA.R_Erdos642_erdos_642_variants_upper_bound_n_log_pow_eight_R1.H2 := by
  unfold OMA.R_Erdos642_erdos_642_variants_upper_bound_n_log_pow_eight_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.R1.H2
-- END Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.R1

-- BEGIN Erdos643.erdos_643.parts.ii.R1
section

-- Reduction Erdos643.erdos_643.parts.ii.R1 of Erdős Problem 643 — ii
-- Credit: @marcusbuffett
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos643_erdos_643_parts_ii_R1

/- Binomial estimates adapted from Yilin Liu, icekylinx/jsp-000523-proof,
commit 59d41a6a1f3b8f99f148fa21b21e834525eed3a5 (Apache-2.0).
The star and squeeze below use the pinned hypergraph definitions. -/

open Filter Erdos643

def H1 : Prop := ∀ n : ℕ,
  Hypergraph.extremalNumber n 3 (fun H ↦ ¬ H.HasRepeatedDisjointUnion) ≤ n.choose 2

def H2 : Prop := ∀ r : ℕ, 4 ≤ r → ∀ᶠ n : ℕ in atTop,
  Hypergraph.extremalNumber n r (fun H ↦ ¬ H.HasRepeatedDisjointUnion) ≤ n.choose (r - 1) + n

/-- Clearing denominators in Mathlib's binomial lower bound. -/
theorem pow_sub_le_factorial_mul_choose (n t : ℕ) :
    (n + 1 - t) ^ t ≤ t.factorial * n.choose t := by
  have hq := Nat.pow_le_choose (α := ℚ) t n
  have hf : (0 : ℚ) < (t.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos t
  rw [div_le_iff₀ hf] at hq
  have hNat : (n + 1 - t) ^ t ≤ n.choose t * t.factorial := by
    exact_mod_cast hq
  simpa [Nat.mul_comm] using hNat

/-- The elementary ratio between a star and its ambient shadow layer. -/
theorem shifted_choose_ratio (n k : ℕ) (hn : k + 1 ≤ n) :
    ((n - 1).choose k : ℝ) / (n.choose k : ℝ) = 1 - (k : ℝ) / n := by
  have hn1 : 1 ≤ n := by omega
  have hPos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hNat := Nat.choose_mul_succ_eq (n - 1) k
  rw [Nat.sub_add_cancel hn1] at hNat
  have hEqNat : ((n - 1).choose k : ℝ) * n = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast hNat
  rw [Nat.cast_sub (show k ≤ n by omega)] at hEqNat
  have hEq := hEqNat
  apply (div_eq_iff hPos.ne').2
  field_simp [hnPos.ne']
  nlinarith only [hEq]

/-- A fixed binomial coefficient of order at least two dominates a
quadratic term, with an explicit constant. -/
theorem quadratic_le_factorial_choose (n k : ℕ) (hk : 2 ≤ k) (hn : 2 * k + 4 ≤ n) :
    n ^ 2 ≤ 4 * k.factorial * n.choose k := by
  let b := n + 1 - k
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hnb : n ≤ 2 * b := by dsimp [b]; omega
  have hp : b ^ 2 ≤ b ^ k := Nat.pow_le_pow_right hb hk
  have hChoose := pow_sub_le_factorial_mul_choose n k
  have hSq := Nat.pow_le_pow_left hnb 2
  change b ^ k ≤ k.factorial * n.choose k at hChoose
  nlinarith only [hSq, hp, hChoose]

/-- Every nonnegative linear-size error is negligible relative to a
fixed binomial coefficient of order at least two. -/
theorem linear_error_choose_ratio_tendsto_zero
    (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℕ)
    (hf : ∀ᶠ n in atTop, f n ≤ n + 1) :
    Tendsto (fun n => (f n : ℝ) / (n.choose k : ℝ)) atTop (nhds 0) := by
  have hUpper := tendsto_const_div_atTop_nhds_zero_nat (8 * (k.factorial : ℝ))
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hUpper
  filter_upwards [hf, eventually_ge_atTop (2 * k + 4)] with n hfn hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < n := by linarith
  have hChoosePos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hQuadratic : (n : ℝ) ^ 2 ≤ 4 * (k.factorial : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast quadratic_le_factorial_choose n k hk hn
  have hF : (f n : ℝ) ≤ 2 * n := by
    have h : (f n : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hfn
    linarith
  apply (div_le_div_iff₀ hChoosePos hnPos).2
  nlinarith only [mul_le_mul_of_nonneg_right hF hnPos.le, hQuadratic]

/-- Fixed-rank stars have coefficient one in the ambient binomial scale. -/
theorem shifted_choose_ratio_tendsto_one (k : ℕ) :
    Tendsto (fun n => ((n - 1).choose k : ℝ) / (n.choose k : ℝ)) atTop (nhds 1) := by
  have hLimit : Tendsto (fun n : ℕ => 1 - (k : ℝ) / n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  exact (shifted_choose_ratio n k hn).symm

private theorem star_lower (r n : ℕ) (hr : 1 ≤ r) (hn : 0 < n) :
    (n-1).choose (r-1) ≤ forcingThreshold n r := by
  classical
  let c : Fin n := ⟨0, hn⟩
  let H := ((Finset.univ : Finset (Fin n)).powersetCard r).filter ({c} ⊆ ·)
  have hcard : H.card = (n-1).choose (r-1) := by
    simpa [H] using Finset.card_filter_powersetCard_subset ({c} : Finset (Fin n))
      Finset.univ r (by simp) (by simpa using hr)
  have hfree : ¬ H.HasRepeatedDisjointUnion := by
    rintro ⟨A, hA, B, hB, C, hC, D, hD, hAB, _⟩
    have ha : c ∈ A := (Finset.mem_filter.mp hA).2 (by simp)
    have hb : c ∈ B := (Finset.mem_filter.mp hB).2 (by simp)
    exact Finset.disjoint_left.mp hAB ha hb
  rw [← hcard, forcingThreshold]
  apply Nat.le_succ_of_le
  unfold Hypergraph.extremalNumber
  apply Finset.le_sup (b := H)
  have hmem : H ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter
      (fun K ↦ ¬ K.HasRepeatedDisjointUnion) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hfree⟩
  simpa using hmem
end OMA.R_Erdos643_erdos_643_parts_ii_R1
end
-- STEP Erdos643.erdos_643.parts.ii.R1.H1
example : OMA.R_Erdos643_erdos_643_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos643_erdos_643_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos643.erdos_643.parts.ii.R1.H1
-- STEP Erdos643.erdos_643.parts.ii.R1.H2
example : OMA.R_Erdos643_erdos_643_parts_ii_R1.H2 := by
  unfold OMA.R_Erdos643_erdos_643_parts_ii_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos643.erdos_643.parts.ii.R1.H2
-- END Erdos643.erdos_643.parts.ii.R1

-- BEGIN Erdos643.erdos_643.parts.ii.R1.H1.R1
section

namespace OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1

/-- Combinatorial core: the forbidden repeated disjoint union forces the pair-shadow Hall
inequality in every subfamily of a uniform triple system. -/
def H1 : Prop := ∀ n : ℕ, ∀ H : Finset (Finset (Fin n)),
    (∀ e ∈ H, e.card = 3) → ¬ H.HasRepeatedDisjointUnion →
    ∀ F ⊆ H, F.card ≤
      (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        fun p => ∃ e ∈ F, p ⊆ e).card

/-- Finite matching/bookkeeping core: the pair-shadow Hall inequality yields the quadratic
edge bound. -/
def H2 : Prop := ∀ n : ℕ, ∀ H : Finset (Finset (Fin n)),
    (∀ e ∈ H, e.card = 3) →
    (∀ F ⊆ H, F.card ≤
      (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        fun p => ∃ e ∈ F, p ⊆ e).card) →
    H.card ≤ n.choose 2

open scoped Classical in

open scoped Classical in
private lemma mem_adm {n : ℕ} {P : Finset (Finset (Fin n)) → Prop}
    {H : Finset (Finset (Fin n))} :
    H ∈ (((Finset.univ : Finset (Fin n)).powersetCard 3).powerset.filter P) ↔
      H ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ P H := by
  rw [Finset.mem_filter, Finset.mem_powerset]

open scoped Classical in
private lemma extremal_le {n b : ℕ} {P : Finset (Finset (Fin n)) → Prop}
    (h : ∀ H : Finset (Finset (Fin n)),
      H ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3 → P H → H.card ≤ b) :
    Hypergraph.extremalNumber n 3 P ≤ b := by
  unfold Hypergraph.extremalNumber
  exact Finset.sup_le fun H hH => h H (mem_adm.mp hH).1 (mem_adm.mp hH).2
end OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1
end
-- STEP Erdos643.erdos_643.parts.ii.R1.H1.R1.H2
example : OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos643.erdos_643.parts.ii.R1.H1.R1.H2
-- END Erdos643.erdos_643.parts.ii.R1.H1.R1

-- BEGIN Erdos643.erdos_643.parts.ii.R1.H1.R1.H1.R1
section

-- Reduction Erdos643.erdos_643.parts.ii.R1.H1.R1.H1.R1 of step Erdos643.erdos_643.parts.ii.R1.H1.R1.H1
-- Credit: @hafidh561
--
-- The step is the pair-shadow Hall inequality for a family of triples: every subfamily has at most
-- as many edges as two-element subsets of its edges. This reduction splits it by the structural
-- dichotomy that the statement is built on: does the family contain two disjoint edges at all.
--
-- The two halves are different theorems, not one statement and its negation.
--  * H1 is the pairwise intersecting case. It does not use the hypothesis on repeated disjoint
--    unions at all (that hypothesis is vacuous there), and it is tight: the ten triples of a five
--    point set give ten edges and ten pairs, so any proof of H1 has to be exact.
--  * H2 is the case in which two disjoint edges exist. There the uniqueness of the disjoint-pair
--    decomposition of every six point set is the entire content: it is what rules out the
--    compressing configurations, so a proof of H2 has to use it essentially.
--
-- The glue below only needs that a subfamily inherits the two hypotheses, which is immediate for
-- uniformity and is proved below for the repeated disjoint union.

namespace OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R1

open Finset

/-- H1: the pairwise intersecting case. No two distinct edges are disjoint, so the hypothesis on
repeated disjoint unions is vacuous; the bound is tight at the triples of a five point set. -/
def H1 : Prop := ∀ n : ℕ, ∀ F : Finset (Finset (Fin n)),
    (∀ e ∈ F, e.card = 3) → (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Disjoint A B) →
    F.card ≤
      (((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun p => ∃ e ∈ F, p ⊆ e).card

/-- H2: the case with two disjoint edges. The uniqueness of the disjoint-pair decomposition of each
six point set is the content here, and it has to be used. -/
def H2 : Prop := ∀ n : ℕ, ∀ F : Finset (Finset (Fin n)),
    (∀ e ∈ F, e.card = 3) → ¬ F.HasRepeatedDisjointUnion →
    (∃ A ∈ F, ∃ B ∈ F, Disjoint A B) →
    F.card ≤
      (((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun p => ∃ e ∈ F, p ⊆ e).card

/-- A repeated disjoint union inside a subfamily is one inside the family. -/
theorem repeated_of_subset {n : ℕ} {F H : Finset (Finset (Fin n))} (hFH : F ⊆ H)
    (h : F.HasRepeatedDisjointUnion) : H.HasRepeatedDisjointUnion := by
  obtain ⟨A, hA, B, hB, C, hC, D, hD, hAB, hCD, hun, hne1, hne2, hne3, hne4, hne5, hne6⟩ := h
  exact ⟨A, hFH hA, B, hFH hB, C, hFH hC, D, hFH hD, hAB, hCD, hun,
    hne1, hne2, hne3, hne4, hne5, hne6⟩
end OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R1
end
-- STEP Erdos643.erdos_643.parts.ii.R1.H1.R1.H1.R1.H1
example : OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos643.erdos_643.parts.ii.R1.H1.R1.H1.R1.H1
-- END Erdos643.erdos_643.parts.ii.R1.H1.R1.H1.R1

-- BEGIN Erdos643.erdos_643.parts.ii.R1.H1.R1.H1.R2
section

namespace OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R2

open scoped Classical

/-- Intersecting core case: a 3-uniform family in which every pair inside an edge lies in a
second edge, and any two distinct edges meet, has at most as many edges as covered pairs. -/
def H1 : Prop := ∀ n : ℕ, ∀ F : Finset (Finset (Fin n)),
    (∀ e ∈ F, e.card = 3) →
    (∀ e ∈ F, ∀ p ∈ e.powersetCard 2, ∃ e' ∈ F, e' ≠ e ∧ p ⊆ e') →
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Disjoint A B) →
    F.card ≤
      (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        fun p => ∃ e ∈ F, p ⊆ e).card

/-- Non-intersecting core case: a 3-uniform family without repeated disjoint unions, in which
every pair inside an edge lies in a second edge and some two edges are disjoint, has at most as
many edges as covered pairs. -/
def H2 : Prop := ∀ n : ℕ, ∀ F : Finset (Finset (Fin n)),
    (∀ e ∈ F, e.card = 3) → ¬ F.HasRepeatedDisjointUnion →
    (∀ e ∈ F, ∀ p ∈ e.powersetCard 2, ∃ e' ∈ F, e' ≠ e ∧ p ⊆ e') →
    (∃ A ∈ F, ∃ B ∈ F, Disjoint A B) →
    F.card ≤
      (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        fun p => ∃ e ∈ F, p ⊆ e).card

/-- Subfamilies inherit the absence of repeated disjoint unions. -/
lemma not_rdu_mono {n : ℕ} {F H : Finset (Finset (Fin n))} (hFH : F ⊆ H)
    (hfree : ¬ H.HasRepeatedDisjointUnion) : ¬ F.HasRepeatedDisjointUnion := by
  rintro ⟨A, hA, B, hB, C, hC, D, hD, hrest⟩
  exact hfree ⟨A, hFH hA, B, hFH hB, C, hFH hC, D, hFH hD, hrest⟩

/-- Removing an edge that is the only one containing one of its pairs loses that pair from
the pair shadow, so the shadow shrinks by at least one. -/
lemma shadow_erase_lt {n : ℕ} {F : Finset (Finset (Fin n))} {e p : Finset (Fin n)}
    (he : e ∈ F) (hp : p ∈ e.powersetCard 2) (huniq : ∀ e' ∈ F, p ⊆ e' → e' = e) :
    (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        fun q => ∃ f ∈ F.erase e, q ⊆ f).card <
      (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        fun q => ∃ f ∈ F, q ⊆ f).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      have hp' := Finset.mem_powersetCard.mp hp
      exact ⟨⟨Finset.subset_univ p, hp'.2⟩, e, he, hp'.1⟩
    · rw [Finset.mem_filter]
      rintro ⟨-, f, hf, hpf⟩
      exact (Finset.mem_erase.mp hf).1 (huniq f (Finset.mem_of_mem_erase hf) hpf)
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    obtain ⟨hq1, f, hf, hqf⟩ := hq
    exact ⟨hq1, f, Finset.mem_of_mem_erase hf, hqf⟩
end OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R2
end
-- STEP Erdos643.erdos_643.parts.ii.R1.H1.R1.H1.R2.H1
example : OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R2.H1 := by
  unfold OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos643.erdos_643.parts.ii.R1.H1.R1.H1.R2.H1
-- END Erdos643.erdos_643.parts.ii.R1.H1.R1.H1.R2

-- BEGIN Erdos643.erdos_643.parts.ii.R2
section

/-!
Assembly of the independently verified rank-three and higher-rank proofs.
-/

namespace Erdos643Star

/- Binomial estimates adapted from Yilin Liu, icekylinx/jsp-000523-proof,
commit 59d41a6a1f3b8f99f148fa21b21e834525eed3a5 (Apache-2.0).
The star and squeeze below use the pinned hypergraph definitions. -/

open Filter Erdos643

/-- Clearing denominators in Mathlib's binomial lower bound. -/
theorem pow_sub_le_factorial_mul_choose (n t : ℕ) :
    (n + 1 - t) ^ t ≤ t.factorial * n.choose t := by
  have hq := Nat.pow_le_choose (α := ℚ) t n
  have hf : (0 : ℚ) < (t.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos t
  rw [div_le_iff₀ hf] at hq
  have hNat : (n + 1 - t) ^ t ≤ n.choose t * t.factorial := by
    exact_mod_cast hq
  simpa [Nat.mul_comm] using hNat

/-- The elementary ratio between a star and its ambient shadow layer. -/
theorem shifted_choose_ratio (n k : ℕ) (hn : k + 1 ≤ n) :
    ((n - 1).choose k : ℝ) / (n.choose k : ℝ) = 1 - (k : ℝ) / n := by
  have hn1 : 1 ≤ n := by omega
  have hPos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hNat := Nat.choose_mul_succ_eq (n - 1) k
  rw [Nat.sub_add_cancel hn1] at hNat
  have hEqNat : ((n - 1).choose k : ℝ) * n = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast hNat
  rw [Nat.cast_sub (show k ≤ n by omega)] at hEqNat
  have hEq := hEqNat
  apply (div_eq_iff hPos.ne').2
  field_simp [hnPos.ne']
  nlinarith only [hEq]

/-- A fixed binomial coefficient of order at least two dominates a
quadratic term, with an explicit constant. -/
theorem quadratic_le_factorial_choose (n k : ℕ) (hk : 2 ≤ k) (hn : 2 * k + 4 ≤ n) :
    n ^ 2 ≤ 4 * k.factorial * n.choose k := by
  let b := n + 1 - k
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hnb : n ≤ 2 * b := by dsimp [b]; omega
  have hp : b ^ 2 ≤ b ^ k := Nat.pow_le_pow_right hb hk
  have hChoose := pow_sub_le_factorial_mul_choose n k
  have hSq := Nat.pow_le_pow_left hnb 2
  change b ^ k ≤ k.factorial * n.choose k at hChoose
  nlinarith only [hSq, hp, hChoose]

/-- Every nonnegative linear-size error is negligible relative to a
fixed binomial coefficient of order at least two. -/
theorem linear_error_choose_ratio_tendsto_zero
    (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℕ)
    (hf : ∀ᶠ n in atTop, f n ≤ n + 1) :
    Tendsto (fun n => (f n : ℝ) / (n.choose k : ℝ)) atTop (nhds 0) := by
  have hUpper := tendsto_const_div_atTop_nhds_zero_nat (8 * (k.factorial : ℝ))
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hUpper
  filter_upwards [hf, eventually_ge_atTop (2 * k + 4)] with n hfn hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < n := by linarith
  have hChoosePos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hQuadratic : (n : ℝ) ^ 2 ≤ 4 * (k.factorial : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast quadratic_le_factorial_choose n k hk hn
  have hF : (f n : ℝ) ≤ 2 * n := by
    have h : (f n : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hfn
    linarith
  apply (div_le_div_iff₀ hChoosePos hnPos).2
  nlinarith only [mul_le_mul_of_nonneg_right hF hnPos.le, hQuadratic]

/-- Fixed-rank stars have coefficient one in the ambient binomial scale. -/
theorem shifted_choose_ratio_tendsto_one (k : ℕ) :
    Tendsto (fun n => ((n - 1).choose k : ℝ) / (n.choose k : ℝ)) atTop (nhds 1) := by
  have hLimit : Tendsto (fun n : ℕ => 1 - (k : ℝ) / n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  exact (shifted_choose_ratio n k hn).symm

theorem star_lower (r n : ℕ) (hr : 1 ≤ r) (hn : 0 < n) :
    (n-1).choose (r-1) ≤ forcingThreshold n r := by
  classical
  let c : Fin n := ⟨0, hn⟩
  let H := ((Finset.univ : Finset (Fin n)).powersetCard r).filter ({c} ⊆ ·)
  have hcard : H.card = (n-1).choose (r-1) := by
    simpa [H] using Finset.card_filter_powersetCard_subset ({c} : Finset (Fin n))
      Finset.univ r (by simp) (by simpa using hr)
  have hfree : ¬ H.HasRepeatedDisjointUnion := by
    rintro ⟨A, hA, B, hB, C, hC, D, hD, hAB, _⟩
    have ha : c ∈ A := (Finset.mem_filter.mp hA).2 (by simp)
    have hb : c ∈ B := (Finset.mem_filter.mp hB).2 (by simp)
    exact Finset.disjoint_left.mp hAB ha hb
  rw [← hcard, forcingThreshold]
  apply Nat.le_succ_of_le
  unfold Hypergraph.extremalNumber
  apply Finset.le_sup (b := H)
  have hmem : H ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter
      (fun K ↦ ¬ K.HasRepeatedDisjointUnion) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hfree⟩
  simpa using hmem

end Erdos643Star

namespace OMA.R_Erdos643_erdos_643_parts_ii_R2

open Filter Asymptotics Erdos643 Erdos643Star

private theorem rank_three_limit
    (h3 : ∀ n : ℕ, Hypergraph.extremalNumber n 3 (fun H ↦ ¬ H.HasRepeatedDisjointUnion) ≤ n.choose 2) :
    (fun n ↦ (forcingThreshold n 3 : ℝ)) ~[atTop] (fun n ↦ (n.choose (3 - 1) : ℝ)) := by
  have hz := linear_error_choose_ratio_tendsto_zero 2 (by decide)
    (fun n => n+1) (Eventually.of_forall fun _ => le_rfl)
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).add hz
  rw [add_zero] at hu
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (shifted_choose_ratio_tendsto_one 2) hu
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    change ((n-1).choose 2 : ℝ) ≤ (forcingThreshold n 3 : ℝ)
    exact_mod_cast star_lower 3 n (by decide) hn
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hp : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
    change (forcingThreshold n 3 : ℝ) / _ ≤ 1 + ((n+1 : ℕ) : ℝ) / _
    rw [← div_self hp.ne', ← add_div]
    apply div_le_div_of_nonneg_right _ hp.le
    have h := h3 n
    rw [forcingThreshold]
    exact_mod_cast (show _ ≤ n.choose 2 + (n+1) by omega)

def H1 : Prop :=
  ∀ n : ℕ, Hypergraph.extremalNumber n 3
    (fun H ↦ ¬ H.HasRepeatedDisjointUnion) ≤ n.choose 2

def H2 : Prop :=
  ∀ d : ℕ, (fun n : ℕ ↦ (forcingThreshold n (d+4) : ℝ)) ~[atTop]
    (fun n ↦ (n.choose (d+3) : ℝ))

-- Credit: @MrSeizy
end OMA.R_Erdos643_erdos_643_parts_ii_R2
end
-- STEP Erdos643.erdos_643.parts.ii.R2.H1
example : OMA.R_Erdos643_erdos_643_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos643_erdos_643_parts_ii_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos643.erdos_643.parts.ii.R2.H1
-- STEP Erdos643.erdos_643.parts.ii.R2.H2
example : OMA.R_Erdos643_erdos_643_parts_ii_R2.H2 := by
  unfold OMA.R_Erdos643_erdos_643_parts_ii_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos643.erdos_643.parts.ii.R2.H2
-- END Erdos643.erdos_643.parts.ii.R2

-- BEGIN Erdos643.erdos_643.parts.ii.R3
section

-- Reduction Erdos643.erdos_643.parts.ii.R3 of Erdős Problem 643 (part ii)
-- Credit: @Salofe

/-!
# Erdős 643 (ii): star lower bound and the asymptotic upper bound

Let `e(n)` be the largest number of `t`-sets on `n` labelled vertices containing no two distinct
disjoint pairs with the same union. The forcing threshold is `e(n) + 1`, and the problem asks
whether it is asymptotic to `C(n, t - 1)` for `t ≥ 3`.

* `H1` (the star lower bound): for `1 ≤ t ≤ n`, the `C(n - 1, t - 1)` sets of size `t` through a
  fixed vertex pairwise intersect, so no two of them are disjoint and the family is admissible.
  Hence `C(n - 1, t - 1) ≤ e(n)`.
* `H2` (the open upper bound): for `t ≥ 3` and every `ε > 0`, eventually
  `e(n) ≤ (1 + ε) C(n, t - 1)`.

Since `C(n - 1, t - 1) = C(n, t - 1) (1 - (t - 1) / n)` and `C(n, t - 1)` tends to infinity,
the ratio `(e(n) + 1) / C(n, t - 1)` is squeezed to `1`.
-/

namespace OMA.R_Erdos643_erdos_643_parts_ii_R3

open Filter Asymptotics

/-- The star lower bound for the avoiding extremal number. -/
def H1 : Prop := ∀ t n : ℕ, 1 ≤ t → t ≤ n →
  (n - 1).choose (t - 1) ≤ Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion)

/-- The asymptotic upper bound. -/
def H2 : Prop := ∀ t : ℕ, 3 ≤ t → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
  (Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion) : ℝ) ≤
    (1 + ε) * (n.choose (t - 1) : ℝ)

/-- `C(m + k, k) ≥ m + 1` for `k ≥ 1`. -/
lemma choose_ge_of_add (m k : ℕ) (hk : 1 ≤ k) : m + 1 ≤ (m + k).choose k := by
  rw [← Nat.choose_symm_add]
  have h1 : (m + 1).choose m = m + 1 := by
    rw [show m + 1 = m + 1 from rfl, Nat.choose_succ_self_right]
  calc m + 1 = (m + 1).choose m := h1.symm
    _ ≤ (m + k).choose m := Nat.choose_le_choose m (by omega)
end OMA.R_Erdos643_erdos_643_parts_ii_R3
end
-- STEP Erdos643.erdos_643.parts.ii.R3.H1
example : OMA.R_Erdos643_erdos_643_parts_ii_R3.H1 := by
  unfold OMA.R_Erdos643_erdos_643_parts_ii_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos643.erdos_643.parts.ii.R3.H1
-- END Erdos643.erdos_643.parts.ii.R3

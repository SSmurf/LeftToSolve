import OMAStatements.S_mo_440896
import Mathlib

namespace OMA.Aux440896
open OMA.S_mo_440896
open scoped Pointwise

lemma lower_cont (X : Type) [TopologicalSpace X] [Monoid X] [ContinuousMul X] :
    ContinuousSetMul X (lowerVietoris X) := by
  unfold ContinuousSetMul
  let τ : TopologicalSpace (Set X) := lowerVietoris X
  show Continuous (fun p : Set X × Set X => p.1 * p.2)
  apply continuous_generateFrom_iff.mpr
  rintro S ⟨U, hU, rfl⟩
  rw [isOpen_prod_iff]
  intro A B hAB
  obtain ⟨x, hxAB, hxU⟩ := hAB
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hxAB
  have hmul : IsOpen ((fun p : X × X => p.1 * p.2) ⁻¹' U) := hU.preimage continuous_mul
  rw [isOpen_prod_iff] at hmul
  obtain ⟨V, W, hV, hW, haV, hbW, hVW⟩ := hmul a b hxU
  refine ⟨{A' | (A' ∩ V).Nonempty}, {B' | (B' ∩ W).Nonempty}, ?_, ?_, ⟨a, ha, haV⟩,
    ⟨b, hb, hbW⟩, ?_⟩
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨V, hV, rfl⟩
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨W, hW, rfl⟩
  · rintro ⟨A', B'⟩ ⟨⟨a', ha', ha'V⟩, ⟨b', hb', hb'W⟩⟩
    exact ⟨a' * b', Set.mul_mem_mul ha' hb', hVW (Set.mk_mem_prod ha'V hb'W)⟩

lemma single_nhds {X : Type} [TopologicalSpace X] (g : Set (Set (Set X)))
    (hg : ∀ S ∈ g, ∀ x : X, {x} ∈ S →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ({y} : Set X) ∈ S)
    (S : Set (Set X)) (hS : TopologicalSpace.GenerateOpen g S) :
    ∀ x : X, {x} ∈ S → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ({y} : Set X) ∈ S := by
  induction hS with
  | basic s hs => exact hg s hs
  | univ => intro x _; exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ => trivial⟩
  | inter s t _ _ ihs iht =>
    intro x hx
    obtain ⟨U, hU, hxU, hU'⟩ := ihs x hx.1
    obtain ⟨V, hV, hxV, hV'⟩ := iht x hx.2
    exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun y hy => ⟨hU' y hy.1, hV' y hy.2⟩⟩
  | sUnion K _ ih =>
    intro x hx
    obtain ⟨s, hsK, hxs⟩ := hx
    obtain ⟨U, hU, hxU, hU'⟩ := ih s hsK x hxs
    exact ⟨U, hU, hxU, fun y hy => ⟨s, hsK, hU' y hy⟩⟩

lemma counter (g : Set (Set (Set ℝ)))
    (hg : ∀ S ∈ g, ∀ x : ℝ, {x} ∈ S →
      ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ({y} : Set ℝ) ∈ S)
    (hmem : {A : Set ℝ | A ⊆ Metric.ball (0 : ℝ) 1} ∈ g) :
    ¬ ContinuousSetMul ℝ (TopologicalSpace.generateFrom g) := by
  intro hc
  unfold ContinuousSetMul at hc
  let τ : TopologicalSpace (Set ℝ) := TopologicalSpace.generateFrom g
  have hc' : Continuous (fun p : Set ℝ × Set ℝ => p.1 * p.2) := hc
  have hO : IsOpen {A : Set ℝ | A ⊆ Metric.ball (0 : ℝ) 1} :=
    TopologicalSpace.isOpen_generateFrom_of_mem hmem
  have hP := hO.preimage hc'
  rw [isOpen_prod_iff] at hP
  obtain ⟨u, v, hu, hv, h0u, huv, hsub⟩ := hP {0} Set.univ (by
    intro x hx
    obtain ⟨a, ha, b, -, rfl⟩ := Set.mem_mul.mp hx
    rw [Set.mem_singleton_iff.mp ha]
    simp)
  obtain ⟨U, hU, h0U, hU'⟩ := single_nhds g hg u hu 0 h0u
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  have hy : ε / 2 ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  have hmemP := hsub (Set.mk_mem_prod (hU' _ hy) huv)
  have h2 : ε / 2 * (4 / ε) ∈ ({ε / 2} : Set ℝ) * Set.univ :=
    Set.mul_mem_mul (Set.mem_singleton _) (Set.mem_univ _)
  have e : ε / 2 * (4 / ε) = 2 := by field_simp; norm_num
  rw [e] at h2
  have h3 := hmemP h2
  rw [Metric.mem_ball, Real.dist_eq] at h3
  norm_num at h3

end OMA.Aux440896

open OMA.S_mo_440896 OMA.Aux440896 in
theorem OMA.solution : type_of% @OMA.S_mo_440896.main := by
  refine ⟨fun X _ _ _ => lower_cont X, ?_, ?_⟩
  · intro h
    refine counter {S | ∃ U : Set ℝ, IsOpen U ∧ S = {A | A ⊆ U}} ?_
      ⟨Metric.ball 0 1, Metric.isOpen_ball, rfl⟩ (h ℝ)
    rintro S ⟨U, hU, rfl⟩ x hx
    exact ⟨U, hU, hx rfl, fun y hy z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hy⟩
  · intro h
    refine counter ({S | ∃ U : Set ℝ, IsOpen U ∧ S = {A | (A ∩ U).Nonempty}} ∪
      {S | ∃ U : Set ℝ, IsOpen U ∧ S = {A | A ⊆ U}}) ?_
      (Or.inr ⟨Metric.ball 0 1, Metric.isOpen_ball, rfl⟩) (h ℝ)
    rintro S (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩) x hx
    · obtain ⟨z, hz, hzU⟩ := hx
      rw [Set.mem_singleton_iff.mp hz] at hzU
      exact ⟨U, hU, hzU, fun y hy => ⟨y, rfl, hy⟩⟩
    · exact ⟨U, hU, hx rfl, fun y hy z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hy⟩

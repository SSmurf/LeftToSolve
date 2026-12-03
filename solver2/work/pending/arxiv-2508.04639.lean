import OMAStatements.S_arxiv_2508_04639
import Mathlib

namespace OMA.Aux250804639

open OMA.S_arxiv_2508_04639

/-- The indicator of the origin: measurable but not continuous. -/
noncomputable def g : ℝ → ℝ := fun x => if x = 0 then 1 else 0

lemma g_not_cont : ¬ Continuous g := by
  intro h
  have hcl : IsClosed (g ⁻¹' {0}) := isClosed_singleton.preimage h
  have hset : g ⁻¹' {0} = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, g]
    by_cases hx : x = 0 <;> simp [hx]
  rw [hset, isClosed_compl_iff] at hcl
  exact not_isOpen_singleton (0 : ℝ) hcl

/-- The embedding `c ↦ c • g` of the line into functions. -/
noncomputable def embed : ℝ →ₗ[ℝ] (ℝ → ℝ) := LinearMap.toSpanSingleton ℝ (ℝ → ℝ) g

lemma embed_apply (c x : ℝ) : embed c x = c * g x := rfl

lemma embed_inj : Function.Injective embed := by
  intro c d h
  have h0 := congrFun h 0
  rw [embed_apply, embed_apply] at h0
  simpa [g] using h0

lemma embed_meas (v : ℝ) : @Measurable ℝ ℝ (borel ℝ) (borel ℝ) (embed v) := by
  have h : Measurable (fun x : ℝ => v * g x) := by
    apply Measurable.const_mul
    exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  exact h

lemma embed_one : embed 1 = g := by
  funext x
  rw [embed_apply, one_mul]

end OMA.Aux250804639

open OMA.Aux250804639 OMA.S_arxiv_2508_04639 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_04639.main) := by
  intro h
  have horth : Orthonormal ℝ (fun _ : Unit => (1 : ℝ)) := by
    constructor
    · intro i
      simp
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  have hspan : (Submodule.span ℝ (Set.range (fun _ : Unit => (1 : ℝ)))).topologicalClosure = ⊤ := by
    have h1 : Submodule.span ℝ (Set.range (fun _ : Unit => (1 : ℝ))) = ⊤ := by
      rw [Set.range_const]
      exact eq_top_iff.2 (fun x _ => Submodule.mem_span_singleton.2 ⟨x, by simp⟩)
    rw [eq_top_iff]
    exact le_trans (le_of_eq h1.symm) (Submodule.le_topologicalClosure _)
  have key := h ℝ ℝ Unit embed (fun _ => (1 : ℝ)) embed_inj embed_meas horth hspan
  have hord : basisOrder Unit = some 1 := by
    unfold basisOrder
    rw [if_pos (inferInstance : Finite Unit)]
    simp
  obtain ⟨a, -, hF, -⟩ := key
  rw [hord] at hF
  have hs := hF.1 ()
  rw [embed_one] at hs
  exact g_not_cont hs.1.continuous

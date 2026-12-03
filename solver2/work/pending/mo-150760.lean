import OMAStatements.S_mo_150760
import Mathlib

namespace OMA.Aux150760

open MeasureTheory Filter Topology OMA.S_mo_150760

theorem integrable_of_bdd {E : Type} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (f : E → ℝ) (hf : IsBddMeas f) : Integrable f μ := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

noncomputable def U : Ultrafilter ℕ := hyperfilter ℕ

noncomputable def P (f : ℕ → ℝ) : ℕ → ℝ := fun _ => limUnder (U : Filter ℕ) f

theorem bdd_of {f : ℕ → ℝ} (hf : IsBddMeas f) : ∃ C : ℝ, ∀ x, |f x| ≤ C := hf.2

theorem tend (f : ℕ → ℝ) (hf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Tendsto f (U : Filter ℕ) (𝓝 (limUnder (U : Filter ℕ) f)) := by
  obtain ⟨C, hC⟩ := hf
  have hle : ((U.map f : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [le_principal_iff]
    show Set.Icc (-C) C ∈ Filter.map f (U : Filter ℕ)
    rw [Filter.mem_map]
    exact Filter.univ_mem' (fun n => abs_le.1 (hC n))
  obtain ⟨l, -, hl⟩ := isCompact_Icc.ultrafilter_le_nhds _ hle
  have ht : Tendsto f (U : Filter ℕ) (𝓝 l) := hl
  rw [ht.limUnder_eq]
  exact ht

theorem isBdd_all (f : ℕ → ℝ) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : IsBddMeas f :=
  ⟨Measurable.of_discrete, C, hC⟩

theorem P_markov : IsMarkovOperator P := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨C, hC⟩ := hf.2
    refine ⟨measurable_const, C, fun x => ?_⟩
    have ht := tend f ⟨C, hC⟩
    have hmem : limUnder (U : Filter ℕ) f ∈ Set.Icc (-C) C :=
      isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun n => abs_le.1 (hC n))
    exact abs_le.2 hmem
  · intro f g hf hg
    funext x
    have h := (tend f hf.2).add (tend g hg.2)
    exact h.limUnder_eq
  · intro c f hf
    funext x
    have h := (tend f hf.2).const_smul c
    exact h.limUnder_eq
  · funext x
    exact (tendsto_const_nhds (x := (1 : ℝ)) (f := (U : Filter ℕ))).limUnder_eq
  · intro f hf hpos x
    exact ge_of_tendsto' (tend f hf.2) hpos

theorem P_single (k : ℕ) : P (Set.indicator {k} 1) 0 = 0 := by
  have h : Tendsto (Set.indicator ({k} : Set ℕ) (1 : ℕ → ℝ)) (U : Filter ℕ) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    have hk : ({k} : Set ℕ)ᶜ ∈ (U : Filter ℕ) :=
      hyperfilter_le_cofinite (Set.finite_singleton k).compl_mem_cofinite
    filter_upwards [hk] with n hn
    exact (Set.indicator_of_notMem hn _).symm
  exact h.limUnder_eq

end OMA.Aux150760

open OMA.Aux150760 OMA.S_mo_150760 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_150760.main := by
  constructor
  · intro E _ κ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      obtain ⟨C, hC⟩ := hf.2
      refine ⟨(StronglyMeasurable.integral_kernel hf.1.stronglyMeasurable).measurable, C,
        fun x => ?_⟩
      have h := norm_integral_le_of_norm_le_const (μ := κ x) (f := f) (C := C)
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC y)
      simpa using h
    · intro f g hf hg
      funext x
      exact integral_add (integrable_of_bdd (κ x) f hf) (integrable_of_bdd (κ x) g hg)
    · intro c f hf
      funext x
      exact integral_smul c f
    · funext x
      simp
    · intro f hf hpos x
      exact integral_nonneg hpos
  · refine ⟨ℕ, ⊤, P, P_markov, ?_⟩
    rintro ⟨κ, hκ, hgen⟩
    have hz : ∀ k : ℕ, κ 0 {k} = 0 := by
      intro k
      have h1 := hgen (Set.indicator {k} 1) (isBdd_all _ 1 (fun x => by
        by_cases hx : x ∈ ({k} : Set ℕ)
        · rw [Set.indicator_of_mem hx]; simp
        · rw [Set.indicator_of_notMem hx]; simp)) 0
      rw [P_single, integral_indicator_one (MeasurableSet.singleton k)] at h1
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h1.symm
    have hu : κ 0 Set.univ = 0 := by
      have : (Set.univ : Set ℕ) = ⋃ k : ℕ, {k} := by ext x; simp
      rw [this]
      exact measure_iUnion_null hz
    rw [measure_univ] at hu
    exact one_ne_zero hu

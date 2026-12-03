import OMAStatements.S_mo_339934
import Mathlib

namespace OMA.Aux339934
open OMA.S_mo_339934
open MeasureTheory hiding extend

noncomputable def cst (c : ℝ) : E := ContinuousMap.const _ c

lemma extend_add (c : ℝ) (f : E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    extend (cst c + f) t = c + extend f t := by
  unfold extend
  rw [dif_pos ht, dif_pos ht]
  rfl

lemma nd_add (c : ℝ) (f : E) (h : IsNowhereDifferentiable f) :
    IsNowhereDifferentiable (cst c + f) := by
  intro x hx hd
  apply h x hx
  have h2 : DifferentiableWithinAt ℝ (fun t => extend (cst c + f) t - c) (Set.Icc (0:ℝ) 1) x :=
    hd.sub_const c
  refine h2.congr (fun t ht => ?_) ?_
  · rw [extend_add c f t ht]; ring
  · rw [extend_add c f x hx]; ring

lemma nd_iff (c : ℝ) (f : E) :
    IsNowhereDifferentiable (cst c + f) ↔ IsNowhereDifferentiable f := by
  refine ⟨fun h => ?_, nd_add c f⟩
  have := nd_add (-c) _ h
  have e : cst (-c) + (cst c + f) = f := by
    ext t; simp [cst]
  rwa [e] at this

def zero01 : Set.Icc (0:ℝ) 1 := ⟨0, le_refl _, zero_le_one⟩

def S (k : ℤ) : Set E := {f | ⌊f zero01⌋ = k}

lemma key [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddLeftInvariant] :
    μ {f : E | IsNowhereDifferentiable f} ≠ 1 := by
  intro h1
  obtain ⟨ND, hND⟩ : ∃ ND : Set E, ND = {f : E | IsNowhereDifferentiable f} := ⟨_, rfl⟩
  rw [← hND] at h1
  have hmeasS : ∀ k, MeasurableSet (S k) := by
    intro k
    have hc : Continuous (fun f : E => f zero01) := continuous_eval_const zero01
    have : S k = (fun f : E => f zero01) ⁻¹' (Set.Ico (k:ℝ) (k+1)) := by
      ext f
      show ⌊f zero01⌋ = k ↔ (k:ℝ) ≤ f zero01 ∧ f zero01 < k + 1
      exact Int.floor_eq_iff
    rw [this]
    exact hc.measurable measurableSet_Ico
  have htrans : ∀ k : ℤ, μ (ND ∩ S k) = μ (ND ∩ S 0) := by
    intro k
    have : (fun h : E => cst (-(k:ℝ)) + h) ⁻¹' (ND ∩ S 0) = ND ∩ S k := by
      ext f
      show (cst (-(k:ℝ)) + f ∈ ND ∧ ⌊(cst (-(k:ℝ)) + f) zero01⌋ = 0) ↔ (f ∈ ND ∧ ⌊f zero01⌋ = k)
      rw [hND]
      show (IsNowhereDifferentiable (cst (-(k:ℝ)) + f) ∧ ⌊(cst (-(k:ℝ)) + f) zero01⌋ = 0)
        ↔ (IsNowhereDifferentiable f ∧ ⌊f zero01⌋ = k)
      rw [nd_iff]
      have : (cst (-(k:ℝ)) + f) zero01 = f zero01 - k := by
        simp [cst]; ring
      rw [this, Int.floor_sub_intCast]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
    rw [← this, measure_preimage_add]
  have hcover : ND ⊆ ⋃ k : ℤ, ND ∩ S k := by
    intro f hf
    exact Set.mem_iUnion.mpr ⟨⌊f zero01⌋, hf, rfl⟩
  have hm : μ (ND ∩ S 0) ≠ 0 := by
    intro h0
    have : μ ND ≤ ∑' k : ℤ, μ (ND ∩ S k) := (measure_mono hcover).trans (measure_iUnion_le _)
    simp only [htrans, h0, tsum_zero] at this
    rw [h1] at this
    simp at this
  have hB : MeasurableSet (toMeasurable μ ND) := measurableSet_toMeasurable μ ND
  have hBμ : μ (toMeasurable μ ND) = 1 := by rw [measure_toMeasurable, h1]
  have hsub : ND ⊆ toMeasurable μ ND := subset_toMeasurable μ ND
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ => toMeasurable μ ND ∩ S k) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro f ⟨-, hi⟩ ⟨-, hj⟩
    exact hij (hi.symm.trans hj)
  have hsum : ∑' k : ℤ, μ (toMeasurable μ ND ∩ S k) = μ (⋃ k : ℤ, toMeasurable μ ND ∩ S k) :=
    (measure_iUnion hdisj (fun k => hB.inter (hmeasS k))).symm
  have hle : μ (⋃ k : ℤ, toMeasurable μ ND ∩ S k) ≤ 1 := by
    rw [← hBμ]
    exact measure_mono (Set.iUnion_subset fun k => Set.inter_subset_left)
  have hge : ∑' _ : ℤ, μ (ND ∩ S 0) ≤ ∑' k : ℤ, μ (toMeasurable μ ND ∩ S k) := by
    apply ENNReal.tsum_le_tsum
    intro k
    rw [← htrans k]
    exact measure_mono (Set.inter_subset_inter_left _ hsub)
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hm, hsum] at hge
  exact ENNReal.one_ne_top (top_le_iff.mp (hge.trans hle))

end OMA.Aux339934

open OMA.S_mo_339934 OMA.Aux339934 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339934.main) := by
  intro h
  obtain ⟨μ, hinv, h1⟩ := h
  exact @key (borel E) (@BorelSpace.mk E _ (borel E) rfl) μ hinv h1

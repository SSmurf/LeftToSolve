import OMAStatements.S_mo_76969
import Mathlib

namespace OMA.Aux76969

open scoped InnerProductSpace ComplexOrder
open Filter Topology

abbrev C0 := C(unitInterval, ℂ)

/-- The functions vanishing at `0`. -/
def A : Submodule ℂ C0 where
  carrier := {f | f 0 = 0}
  add_mem' := by
    intro f g hf hg
    change (f + g) 0 = 0
    rw [ContinuousMap.add_apply, hf, hg, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c f hf
    change (c • f) 0 = 0
    rw [ContinuousMap.smul_apply, hf, smul_zero]

lemma mem_A (f : C0) : f ∈ A ↔ f 0 = 0 := Iff.rfl

/-- The coordinate function. -/
def idc : C0 := ⟨fun t => ((t : ℝ) : ℂ), by fun_prop⟩

lemma hA (c x : C0) (hx : x ∈ A) : c • x ∈ A := by
  rw [mem_A] at hx ⊢
  rw [smul_eq_mul, ContinuousMap.mul_apply, hx, mul_zero]

/-- A sequence of nonzero points tending to `0`. -/
noncomputable def tseq (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

lemma tseq_tendsto : Tendsto tseq atTop (𝓝 0) := by
  rw [tendsto_subtype_rng]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

lemma hperp (y : C0) (h : ∀ x ∈ A, ⟪x, y⟫_C0 = 0) : y = 0 := by
  have hx : idc * y ∈ A := by
    rw [mem_A, ContinuousMap.mul_apply]
    have : idc 0 = 0 := by simp [idc]
    rw [this, zero_mul]
  have h1 := h _ hx
  rw [WithCStarModule.inner_def] at h1
  have hne : ∀ t : unitInterval, (t : ℝ) ≠ 0 → y t = 0 := by
    intro t ht
    have h2 := congrArg (fun f : C0 => f t) h1
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.zero_apply,
      star_mul'] at h2
    have h3 : idc t = ((t : ℝ) : ℂ) := rfl
    rw [h3] at h2
    have h4 : (((t : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast ht
    have h5 : y t * star (y t) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · rw [h, zero_mul]
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd (star_eq_zero.1 h') h4
        · rw [h', mul_zero]
    rcases mul_eq_zero.1 h5 with h | h
    · exact h
    · simpa using h
  have hseq : ∀ n, y (tseq n) = 0 := by
    intro n
    apply hne
    change (1 : ℝ) / ((n : ℝ) + 1) ≠ 0
    positivity
  have hy0 : y 0 = 0 := by
    have h2 : Tendsto (fun n => y (tseq n)) atTop (𝓝 (y 0)) :=
      (y.continuous.tendsto 0).comp tseq_tendsto
    have h3 : (fun n => y (tseq n)) = fun _ => (0 : ℂ) := funext hseq
    rw [h3] at h2
    exact tendsto_nhds_unique tendsto_const_nhds h2 |>.symm
  ext t
  by_cases ht : (t : ℝ) = 0
  · have : t = 0 := Subtype.ext ht
    rw [this, hy0]
    rfl
  · rw [hne t ht]
    rfl

lemma not_dense : ¬ Dense (A : Set C0) := by
  intro h
  obtain ⟨f, hf1, hf2⟩ := Metric.dense_iff.1 h 1 (1 / 2) (by norm_num)
  rw [Metric.mem_ball, dist_eq_norm] at hf1
  have h1 := (f - 1).norm_coe_le_norm 0
  have h2 : (f - 1) 0 = -1 := by
    rw [ContinuousMap.sub_apply, (mem_A f).1 hf2]
    simp
  rw [h2] at h1
  simp at h1
  linarith

end OMA.Aux76969

open OMA.Aux76969 in
open scoped ComplexOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76969.main) := by
  intro h
  exact not_dense (h C0 C0 A hA hperp)

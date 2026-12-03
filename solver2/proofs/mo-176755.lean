import OMAStatements.S_mo_176755
import Mathlib

namespace OMA.Aux176755

open OMA.S_mo_176755

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The line spanned by `a`. -/
abbrev Sp (a : E) : Submodule ℝ E := Submodule.span ℝ {a}

lemma inf_eq (a x : E) :
    sInf (Set.range fun t : ℝ => ‖x - t • a‖) = ‖(Submodule.Quotient.mk x : E ⧸ Sp a)‖ := by
  apply le_antisymm
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨m, hm, hlt⟩ :=
      Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk x : E ⧸ Sp a) hε
    rw [Submodule.Quotient.eq, Submodule.mem_span_singleton] at hm
    obtain ⟨t, ht⟩ := hm
    have hnorm : ‖x - (-t) • a‖ = ‖m‖ := by
      congr 1
      rw [neg_smul, ht]
      abel
    calc sInf (Set.range fun t : ℝ => ‖x - t • a‖) ≤ ‖x - (-t) • a‖ :=
          csInf_le ⟨0, by
            rintro _ ⟨s, rfl⟩
            exact norm_nonneg _⟩ ⟨-t, rfl⟩
      _ = ‖m‖ := hnorm
      _ < ‖(Submodule.Quotient.mk x : E ⧸ Sp a)‖ + ε := hlt
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨t, rfl⟩
    have hmk : (Submodule.Quotient.mk x : E ⧸ Sp a) = Submodule.Quotient.mk (x - t • a) := by
      rw [Submodule.Quotient.eq]
      have : x - (x - t • a) = t • a := by abel
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
    rw [hmk]
    exact Submodule.Quotient.norm_mk_le _ _

lemma N_eq (ℓ : E →ₗ[ℝ] ℝ) (a x : E) :
    konigWittstockNorm ℓ a x = |ℓ x| + ‖(Submodule.Quotient.mk x : E ⧸ Sp a)‖ := by
  unfold konigWittstockNorm
  rw [inf_eq]

lemma isNorm (ℓ : E →ₗ[ℝ] ℝ) (a : E) (ha : ℓ a = 1) :
    IsRealNorm (konigWittstockNorm ℓ a) := by
  have hcl : IsClosed ((Sp a : Submodule ℝ E) : Set E) := Submodule.closed_of_finiteDimensional _
  refine ⟨fun x => ?_, fun x => ?_, fun c x => ?_, fun x y => ?_⟩
  · rw [N_eq]
    positivity
  · rw [N_eq]
    constructor
    · intro h
      have h1 : |ℓ x| = 0 := by
        linarith [abs_nonneg (ℓ x), norm_nonneg (Submodule.Quotient.mk x : E ⧸ Sp a)]
      have h2 : ‖(Submodule.Quotient.mk x : E ⧸ Sp a)‖ = 0 := by
        linarith [abs_nonneg (ℓ x), norm_nonneg (Submodule.Quotient.mk x : E ⧸ Sp a)]
      rw [norm_eq_zero, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h2
      obtain ⟨t, rfl⟩ := h2
      rw [abs_eq_zero, map_smul, ha, smul_eq_mul, mul_one] at h1
      rw [h1, zero_smul]
    · rintro rfl
      simp
  · rw [N_eq, N_eq, map_smul, smul_eq_mul, abs_mul, Submodule.Quotient.mk_smul, norm_smul,
      Real.norm_eq_abs]
    ring
  · rw [N_eq, N_eq, N_eq, map_add, Submodule.Quotient.mk_add]
    linarith [abs_add_le (ℓ x) (ℓ y),
      norm_add_le (Submodule.Quotient.mk x : E ⧸ Sp a) (Submodule.Quotient.mk y)]

lemma isComplete [CompleteSpace E] (ℓ : E →ₗ[ℝ] ℝ) (a : E) (ha : ℓ a = 1) :
    IsCompleteNorm (konigWittstockNorm ℓ a) := by
  intro x hx
  have hc1 : CauchySeq (fun n => ℓ (x n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hx ε hε
    refine ⟨K, fun m hm n hn => ?_⟩
    have h := hK m hm n hn
    rw [N_eq, map_sub] at h
    rw [Real.dist_eq]
    linarith [norm_nonneg (Submodule.Quotient.mk (x m - x n) : E ⧸ Sp a)]
  have hc2 : CauchySeq (fun n => (Submodule.Quotient.mk (x n) : E ⧸ Sp a)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hx ε hε
    refine ⟨K, fun m hm n hn => ?_⟩
    have h := hK m hm n hn
    rw [N_eq] at h
    rw [dist_eq_norm, ← Submodule.Quotient.mk_sub]
    linarith [abs_nonneg (ℓ (x m - x n))]
  obtain ⟨lam, hlam⟩ := cauchySeq_tendsto_of_complete hc1
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc2
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ L
  refine ⟨u + (lam - ℓ u) • a, fun ε hε => ?_⟩
  rw [Metric.tendsto_atTop] at hlam hL
  obtain ⟨K1, hK1⟩ := hlam (ε / 2) (by linarith)
  obtain ⟨K2, hK2⟩ := hL (ε / 2) (by linarith)
  refine ⟨max K1 K2, fun n hn => ?_⟩
  have h1 := hK1 n (le_of_max_le_left hn)
  have h2 := hK2 n (le_of_max_le_right hn)
  rw [Real.dist_eq] at h1
  rw [dist_eq_norm, ← Submodule.Quotient.mk_sub] at h2
  rw [N_eq]
  have e1 : ℓ (x n - (u + (lam - ℓ u) • a)) = ℓ (x n) - lam := by
    rw [map_sub, map_add, map_smul, ha, smul_eq_mul, mul_one]
    ring
  have e2 : (Submodule.Quotient.mk (x n - (u + (lam - ℓ u) • a)) : E ⧸ Sp a)
      = Submodule.Quotient.mk (x n - u) := by
    rw [Submodule.Quotient.eq]
    have : x n - (u + (lam - ℓ u) • a) - (x n - u) = (-(lam - ℓ u)) • a := by
      rw [neg_smul]
      abel
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  rw [e1, e2]
  linarith

end OMA.Aux176755

open OMA.Aux176755 in
theorem OMA.solution : type_of% @OMA.S_mo_176755.main := by
  intro E _ _ _ ℓ a ha
  exact ⟨isNorm ℓ a ha, isComplete ℓ a ha⟩

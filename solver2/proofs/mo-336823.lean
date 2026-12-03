import OMAStatements.S_mo_336823
import Mathlib

open scoped Manifold ContDiff in
open OMA.S_mo_336823 in
theorem OMA.solution : type_of% @OMA.S_mo_336823.main := by
  intro U hU
  constructor
  · rintro ⟨ε, hε, ⟨f, hf⟩, hall⟩
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨c, hc0, hc1, hcε⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ 1 - ε ≤ c :=
      ⟨max (1 - ε) (1 / 2), lt_max_of_lt_right (by norm_num),
        max_lt (by linarith) (by norm_num), le_max_left _ _⟩
    have hmd : ∀ q ∈ U, MDifferentiableAt (𝓡 2) (𝓡 2) f q := fun q hq =>
      ((hf.1 q hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
    have hsm : ∀ (k : ℕ) (q : Sphere), q ∈ U → ∀ v : TangentSpace (𝓡 2) q,
        ‖mvfderiv (𝓡 2) (c ^ k • f) q v‖ = c ^ k * ‖mvfderiv (𝓡 2) f q v‖ := by
      intro k q hq v
      have e : mvfderiv (𝓡 2) (c ^ k • f) q v = c ^ k • mvfderiv (𝓡 2) f q v := by
        simp [mvfderiv, const_smul_mfderiv (hmd q hq) (c ^ k)]
        exact map_smul (NormedSpace.fromTangentSpace (f q)) (c ^ k) ((mfderiv (𝓡 2) (𝓡 2) f q) v)
      rw [e, norm_smul, Real.norm_of_nonneg (pow_nonneg hc0.le _)]
    have adm : ∀ k : ℕ, AdmissibleMap U ε (c ^ k • f) := by
      intro k
      induction k with
      | zero => simpa using hf
      | succ k ih =>
        have hk := hall _ ih
        refine ⟨?_, ?_⟩
        · have h0 : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : Sphere => c ^ (k + 1)) U :=
            contMDiffOn_const
          exact h0.smul hf.1
        · intro q hq v
          rw [hsm (k + 1) q hq v]
          have h1 := hk q hq v
          rw [hsm k q hq v] at h1
          have h2 := (hf.2 q hq v).2
          have hr : 0 ≤ roundNorm q v := norm_nonneg _
          have hd : 0 ≤ ‖mvfderiv (𝓡 2) f q v‖ := norm_nonneg _
          constructor
          · calc (1 - ε) * roundNorm q v ≤ c * roundNorm q v :=
                  mul_le_mul_of_nonneg_right hcε hr
              _ ≤ c * (c ^ k * ‖mvfderiv (𝓡 2) f q v‖) := mul_le_mul_of_nonneg_left h1 hc0.le
              _ = c ^ (k + 1) * ‖mvfderiv (𝓡 2) f q v‖ := by ring
          · calc c ^ (k + 1) * ‖mvfderiv (𝓡 2) f q v‖ ≤ 1 * ‖mvfderiv (𝓡 2) f q v‖ :=
                  mul_le_mul_of_nonneg_right (pow_le_one₀ hc0.le hc1.le) hd
              _ ≤ (1 + ε) * roundNorm q v := by rw [one_mul]; exact h2
    let v : TangentSpace (𝓡 2) p := (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
    have hr : 0 < roundNorm p v := by
      unfold roundNorm
      rw [norm_pos_iff]
      intro h0
      have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
      have hv := injective_mvfderiv_subtypeVal_sphere (n := 2) p (h0.trans (map_zero _).symm)
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hv
      simp [v] at h1
      exact one_ne_zero h1
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (1 + ε) by positivity) hc1
    have h1 := hall _ (adm k) p hp v
    rw [hsm k p hp v] at h1
    have h2 := (hf.2 p hp v).2
    have h3 : c ^ k * (1 + ε) < 1 := by
      rw [lt_div_iff₀ (by linarith)] at hk
      exact hk
    have h4 : c ^ k * ‖mvfderiv (𝓡 2) f p v‖ ≤ c ^ k * ((1 + ε) * roundNorm p v) :=
      mul_le_mul_of_nonneg_left h2 (pow_nonneg hc0.le _)
    nlinarith
  · rintro rfl
    exact ⟨1, one_pos, ⟨fun _ => 0, contMDiffOn_const, fun p hp => absurd hp (Set.notMem_empty p)⟩,
      fun f _ p hp => absurd hp (Set.notMem_empty p)⟩

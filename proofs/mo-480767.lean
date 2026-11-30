import OMAStatements.S_mo_480767
import Mathlib

open OMA.S_mo_480767 in
theorem OMA.solution : type_of% @OMA.S_mo_480767.main := by
  intro n a
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_min_image Finset.univ
    (fun s : Fin n → Bool => |signedSum a s|) Finset.univ_nonempty
  have hmin : ∀ s, |signedSum a s₀| ≤ |signedSum a s| := fun s => hs₀ s (Finset.mem_univ s)
  have hpos : 0 < Real.exp (-|signedSum a s₀| / 2) := Real.exp_pos _
  have h2 : (0:ℝ) < 2 ^ n := by positivity
  refine ⟨s₀, hmin, by positivity, ?_, ?_, ?_⟩
  · unfold rademacherExpectation
    gcongr
    exact Finset.single_le_sum (f := fun s => Real.exp (-|signedSum a s| / 2))
      (fun s _ => (Real.exp_pos _).le) (Finset.mem_univ s₀)
  · unfold rademacherExpectation
    rw [div_le_iff₀ h2]
    calc ∑ s : Fin n → Bool, Real.exp (-|signedSum a s| / 2)
        ≤ ∑ _s : Fin n → Bool, Real.exp (-|signedSum a s₀| / 2) := by
          apply Finset.sum_le_sum
          intro s _
          apply Real.exp_le_exp.2
          have := hmin s
          linarith
      _ = Real.exp (-|signedSum a s₀| / 2) * 2 ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
          push_cast; ring
  · field_simp

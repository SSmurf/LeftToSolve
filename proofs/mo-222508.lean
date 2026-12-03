import OMAStatements.S_mo_222508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_222508.main := by
  intro n l μ _ _ P m v t hne hmax hinj
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hcon
  push_neg at hcon
  obtain ⟨i0, hi0⟩ := hcon
  have hS : (Finset.univ.filter (fun i => c i ≠ 0)).Nonempty := ⟨i0, by simp [hi0]⟩
  obtain ⟨i, hiS, himax⟩ := @Finset.exists_maximalFor _ _ P.toLE ⟨fun _ _ _ => @le_trans _ P.toPreorder _ _ _⟩ t _ hS
  have hci : c i ≠ 0 := by simpa using hiS
  have h1 := congrFun hc (t i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single i] at h1
  · exact (mul_ne_zero hci (hne i)) h1
  · intro j _ hji
    by_cases hcj : c j = 0
    · simp [hcj]
    · by_contra hne'
      have hv : v j (t i) ≠ 0 := fun h => hne' (by simp [h])
      have h2 := hmax j (t i) hv
      have h3 := himax (by simpa using hcj) h2
      exact hji (hinj (@le_antisymm _ P _ _ h3 h2))
  · intro h; exact absurd (Finset.mem_univ i) h

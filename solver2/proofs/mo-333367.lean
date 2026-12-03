import OMAStatements.S_mo_333367
import Mathlib

open OMA.S_mo_333367 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333367.main) := by
  rintro ⟨c, hc, H⟩
  have h := H 1 one_pos (fun _ => 1) (fun _ => Or.inl rfl)
  have ht : ∀ θ : ℝ, trig 1 (fun _ => 1) θ = 1 := by
    intro θ
    unfold trig
    simp
  have hl : l4norm 1 (fun _ => 1) = 1 := by
    unfold l4norm
    simp only [ht]
    simp [Real.pi_ne_zero]
  rw [hl] at h
  linarith

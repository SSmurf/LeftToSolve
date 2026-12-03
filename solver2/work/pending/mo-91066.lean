import OMAStatements.S_mo_91066
import Mathlib

open OMA.S_mo_91066 in
theorem OMA.solution : type_of% @OMA.S_mo_91066.main := by
  intro n w F heq
  by_cases h : ([] : List (AB ⊕ Fin n)) ∈ F
  · have hmem : [AB.b, AB.a, AB.b] ∈ baPlusB := ⟨1, le_rfl, rfl⟩
    rw [← heq] at hmem
    obtain ⟨u, hu, -⟩ := hmem
    exact hu [] h List.nil_infix
  · have hK : ([] : List (AB ⊕ Fin n)) ∈ {u | ∀ f ∈ F, ¬ f <:+: u} := by
      intro f hf hinf
      rw [List.infix_nil] at hinf
      exact h (hinf ▸ hf)
    have hmem : phi w [] ∈ phi w '' {u | ∀ f ∈ F, ¬ f <:+: u} := ⟨[], hK, rfl⟩
    rw [heq] at hmem
    obtain ⟨m, -, hm⟩ := hmem
    have : phi w [] = [] := rfl
    rw [this] at hm
    simp at hm

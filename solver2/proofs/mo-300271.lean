import OMAStatements.S_mo_300271
import Mathlib

open OMA.S_mo_300271 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_300271.main := by
  intro n d _ _
  refine ⟨⊥, representatives n d, subset_rfl, ?_, ?_, ?_⟩
  · rintro A ⟨r, s, t, rfl, _, hrt, hprim, _⟩
    refine ⟨?_, hprim⟩
    rw [← hrt]
    simp [triangle, Matrix.det_fin_two]
  · intro A hA g hg
    rw [Subgroup.mem_bot] at hg
    rw [hg]
    simpa using hA
  · intro A hA
    refine ⟨A, ⟨hA, 1, Subgroup.mem_bot.mpr rfl, by simp⟩, ?_⟩
    rintro R ⟨_, g, hg, hgA⟩
    rw [Subgroup.mem_bot] at hg
    rw [hg] at hgA
    rw [← hgA]
    simp

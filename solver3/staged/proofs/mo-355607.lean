import OMAStatements.S_mo_355607
import Mathlib

open OMA.S_mo_355607 in
theorem OMA.solution : type_of% @OMA.S_mo_355607.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f r s hr hs
    obtain ⟨⟨y1, hy1⟩, hs2⟩ := hs
    constructor
    · rintro rfl
      exact ⟨⟨y1, hy1⟩, hs2⟩
    · rintro ⟨⟨y0, hy0⟩, h2⟩
      obtain ⟨x0, hx0⟩ := hs2 y0
      obtain ⟨x1, hx1⟩ := h2 y1
      have a1 := hy0 x0
      have a2 := hy1 x1
      simp only [Function.swap] at hx0 a2
      linarith
  · intro X Y f e r hsym hr
    obtain ⟨⟨x0, hx0⟩, h2⟩ := hr
    refine ⟨⟨e x0, fun x => ?_⟩, fun y => ?_⟩
    · have := hsym x (e x0)
      simp only [Function.swap]
      rw [this, Equiv.symm_apply_apply]
      exact hx0 (e x)
    · obtain ⟨y', hy'⟩ := h2 (e.symm y)
      refine ⟨e.symm y', ?_⟩
      have := hsym (e.symm y) y'
      simp only [Function.swap]
      rw [Equiv.apply_symm_apply] at this
      linarith
  · refine ⟨fun p => -Real.cos p.1, (Real.contDiff_cos.comp contDiff_fst).neg, ?_, ?_⟩
    · refine ⟨⟨0, fun _ => by simp⟩, fun x => ⟨0, ?_⟩⟩
      have := Real.cos_le_one x
      simp only
      linarith
    · refine ⟨⟨0, fun x => ?_⟩, fun _ => ⟨Real.pi, by simp⟩⟩
      have := Real.neg_one_le_cos x
      simp only
      linarith

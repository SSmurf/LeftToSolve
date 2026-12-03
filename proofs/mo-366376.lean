import OMAStatements.S_mo_366376
import Mathlib

namespace OMA.Aux366376

open OMA.S_mo_366376

theorem row_bot : row (⊥ : LowerSet (Fin 2)) = LowerSet.Iic 0 := by
  unfold row
  have : {x : Fin 2 | Minimal (fun y => y ∉ (⊥ : LowerSet (Fin 2))) x} = {0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      exact le_antisymm (h.2 (LowerSet.notMem_bot) (Fin.zero_le x)) (Fin.zero_le x)
    · rintro rfl
      exact ⟨LowerSet.notMem_bot, fun y _ _ => Fin.zero_le y⟩
  rw [this, lowerClosure_singleton]

theorem row_top : row (⊤ : LowerSet (Fin 2)) = ⊥ := by
  unfold row
  have : {x : Fin 2 | Minimal (fun y => y ∉ (⊤ : LowerSet (Fin 2))) x} = ∅ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    exact h.1 LowerSet.mem_top
  rw [this, lowerClosure_empty]

theorem row_mid : row (LowerSet.Iic (0 : Fin 2)) = ⊤ := by
  unfold row
  have : {x : Fin 2 | Minimal (fun y => y ∉ LowerSet.Iic (0 : Fin 2)) x} = {1} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have h1 : x ∉ LowerSet.Iic (0 : Fin 2) := h.1
      rw [LowerSet.mem_Iic_iff] at h1
      fin_cases x
      · exact absurd (le_refl _) h1
      · rfl
    · rintro rfl
      refine ⟨?_, fun y hy _ => ?_⟩
      · show (1 : Fin 2) ∉ LowerSet.Iic (0 : Fin 2)
        rw [LowerSet.mem_Iic_iff]; decide
      have hy : y ∉ LowerSet.Iic (0 : Fin 2) := hy
      rw [LowerSet.mem_Iic_iff] at hy
      fin_cases y
      · exact absurd (le_refl _) hy
      · exact le_refl _
  rw [this, lowerClosure_singleton]
  have : (1 : Fin 2) = ⊤ := rfl
  rw [this, LowerSet.Iic_top]

theorem mid_ne_bot : LowerSet.Iic (0 : Fin 2) ≠ ⊥ := by
  intro h
  have : (0 : Fin 2) ∈ LowerSet.Iic (0 : Fin 2) := LowerSet.mem_Iic_iff.2 (le_refl _)
  rw [h] at this
  exact LowerSet.notMem_bot this

theorem mid_ne_top : LowerSet.Iic (0 : Fin 2) ≠ ⊤ := by
  intro h
  have : (1 : Fin 2) ∈ (⊤ : LowerSet (Fin 2)) := LowerSet.mem_top
  rw [← h, LowerSet.mem_Iic_iff] at this
  exact absurd this (by decide)

end OMA.Aux366376

open OMA.Aux366376 OMA.S_mo_366376 in
theorem OMA.solution : type_of% @OMA.S_mo_366376.main := by
  constructor
  · intro h
    have := h ⊤ ⊤ (LowerSet.Iic 0)
    simp only [OMA.S_mo_366376.star, top_inf_eq, inf_top_eq, top_sup_eq, row_top, row_mid, bot_sup_eq, bot_inf_eq,
      row_bot, inf_idem] at this
    exact mid_ne_bot this
  · rintro ⟨e, he⟩
    have h1 := he ⊤
    have h2 := he ⊥
    simp only [OMA.S_mo_366376.star, sup_top_eq, inf_top_eq, top_inf_eq, sup_bot_eq, inf_bot_eq, row_bot] at h1 h2
    have he0 : (0 : Fin 2) ∉ e := by
      intro h0
      have : (0 : Fin 2) ∈ e ⊓ LowerSet.Iic 0 :=
        LowerSet.mem_inf_iff.2 ⟨h0, LowerSet.mem_Iic_iff.2 (le_refl _)⟩
      rw [h2] at this
      exact LowerSet.notMem_bot this
    have hebot : e = ⊥ := by
      ext x
      simp only [SetLike.mem_coe]
      constructor
      · intro hx
        exact absurd (e.lower (Fin.zero_le x) hx) he0
      · intro hx
        exact absurd hx LowerSet.notMem_bot
    rw [hebot, row_bot] at h1
    exact mid_ne_top h1

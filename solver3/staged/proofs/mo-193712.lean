import OMAStatements.S_mo_193712
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_193712.main := by
  intro n G H j h
  calc (G.image fun g => g j).card ≤ (H.image fun g => g j).card := Finset.card_le_card (by
        intro x hx
        rw [Finset.mem_image] at hx ⊢
        obtain ⟨g, hg, rfl⟩ := hx
        obtain ⟨h', hh, e⟩ := h g hg
        exact ⟨h', hh, e⟩)
    _ ≤ H.card := Finset.card_image_le

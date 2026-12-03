import OMAStatements.S_mo_43201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_43201.main := by
  intro G A _ _ f hc
  have part2 : ∀ g₁ g₂ h : G, f (g₁ + g₂) h - f h (g₁ + g₂) =
      (f g₁ h - f h g₁) + (f g₂ h - f h g₂) := by
    intro g1 g2 h
    have e1 : f (g1 + g2) h = f g1 (g2 + h) + f g2 h - f g1 g2 := by
      rw [hc g1 g2 h]
      abel
    have e2 : f h (g1 + g2) = f (h + g1) g2 + f h g1 - f g1 g2 := by
      rw [← hc h g1 g2]
      abel
    have e3 : f g1 (h + g2) = f (g1 + h) g2 + f g1 h - f h g2 := by
      rw [← hc g1 h g2]
      abel
    rw [e1, e2, add_comm g2 h, e3, add_comm g1 h]
    abel
  refine ⟨fun g => sub_self _, part2, ?_⟩
  intro g h1 h2
  have h := part2 h1 h2 g
  rw [← neg_sub (f (h1 + h2) g), h]
  abel

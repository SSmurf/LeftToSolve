import OMAStatements.S_mo_497381
import Mathlib

open OMA.S_mo_497381 in
theorem OMA.solution : type_of% @OMA.S_mo_497381.main := by
  intro L _ μ _ hmono
  constructor
  · rintro ⟨-, -, h0, htri⟩
    constructor
    · intro a b hab
      rcases (hmono hab.le).lt_or_eq with h | h
      · exact h
      · exfalso
        have : valuationDist μ a b = 0 := by
          unfold valuationDist
          rw [inf_eq_left.2 hab.le]; linarith
        exact hab.ne ((h0 a b).1 this)
    · intro a b c hac hbc
      have := htri a c b
      unfold valuationDist at this
      rw [inf_eq_left.2 hac, inf_eq_right.2 hbc] at this
      linarith
  · rintro ⟨hs, hsub⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      unfold valuationDist
      have h1 := hmono (inf_le_left : x ⊓ y ≤ x)
      have h2 := hmono (inf_le_right : x ⊓ y ≤ y)
      linarith
    · intro x y
      unfold valuationDist
      rw [inf_comm]; ring
    · intro x y
      constructor
      · intro h
        unfold valuationDist at h
        have h1 := hmono (inf_le_left : x ⊓ y ≤ x)
        have h2 := hmono (inf_le_right : x ⊓ y ≤ y)
        have e1 : μ (x ⊓ y) = μ x := by linarith
        have e2 : μ (x ⊓ y) = μ y := by linarith
        have l1 : x ⊓ y = x := by
          by_contra hne
          exact (hs (lt_of_le_of_ne inf_le_left hne)).ne e1
        have l2 : x ⊓ y = y := by
          by_contra hne
          exact (hs (lt_of_le_of_ne inf_le_right hne)).ne e2
        exact l1.symm.trans l2
      · rintro rfl
        unfold valuationDist
        rw [inf_idem]; ring
    · intro x y z
      unfold valuationDist
      have h1 := hsub (x ⊓ y) (y ⊓ z) y inf_le_right inf_le_left
      have h2 : μ ((x ⊓ y) ⊓ (y ⊓ z)) ≤ μ (x ⊓ z) :=
        hmono (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
      linarith

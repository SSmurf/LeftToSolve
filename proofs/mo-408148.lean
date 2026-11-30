import OMAStatements.S_mo_408148
import Mathlib

open OMA.S_mo_408148 in
theorem OMA.solution : type_of% @OMA.S_mo_408148.main := by
  intro R _ _
  constructor
  · intro h
    have h1 := h ⟨1, 1, fun _ _ => 1⟩ ⟨1, 1, fun _ _ => 0⟩
    unfold dsum at h1
    have h2 := (Mat.mk.injEq _ _ _ _ _ _).mp h1
    have h3 := congrFun (congrFun (eq_of_heq h2.2.2) 0) 0
    have e1 : (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (fun _ _ => (1 : R)) 0 0 (fun _ _ => (0 : R)) :
          Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)) (0 : Fin (1 + 1)) (0 : Fin (1 + 1)) = 1 := rfl
    have e2 : (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (fun _ _ => (0 : R)) 0 0 (fun _ _ => (1 : R)) :
          Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)) (0 : Fin (1 + 1)) (0 : Fin (1 + 1)) = 0 := rfl
    have h4 : (1 : R) = 0 := by
      rw [← e1, ← e2]
      exact h3
    exact subsingleton_of_zero_eq_one h4.symm
  · intro hs A B
    obtain ⟨ar, ac, ae⟩ := A
    obtain ⟨br, bc, be⟩ := B
    unfold dsum
    have key : ∀ (r r' c c' : ℕ) (_ : r = r') (_ : c = c') (E : Matrix (Fin r) (Fin c) R)
        (E' : Matrix (Fin r') (Fin c') R), (⟨r, c, E⟩ : Mat R) = ⟨r', c', E'⟩ := by
      intro r r' c c' h1 h2 E E'
      subst h1
      subst h2
      congr
      exact Subsingleton.elim _ _
    exact key _ _ _ _ (add_comm _ _) (add_comm _ _) _ _

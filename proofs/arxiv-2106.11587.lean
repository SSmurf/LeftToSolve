import OMAStatements.S_arxiv_2106_11587
import Mathlib

namespace OMA.Aux210611587
open OMA.S_arxiv_2106_11587

lemma finrank_of {F : Type} [Field F] (A C : Operator F) (W : Submodule F (Fin C.1 → F))
    (e : (Fin A.1 → F) ≃ₗ[F] W) : Module.finrank F W = A.1 := by
  rw [← e.finrank_eq, Module.finrank_fin_fun]

lemma char_zero_of_lt {F : Type} [Field F] (A C : Operator F) (h : C.1 < A.1) :
    character A C = 0 := by
  unfold character
  refine Nat.card_eq_zero.mpr (Or.inl ⟨?_⟩)
  rintro ⟨W, e, -⟩
  have h1 := finrank_of A C W e
  have h2 := Submodule.finrank_le W
  rw [Module.finrank_fin_fun] at h2
  omega

lemma similar_of {F : Type} [Field F] (A C : Operator F) (h : A.1 = C.1)
    (W : Submodule F (Fin C.1 → F)) (e : (Fin A.1 → F) ≃ₗ[F] W)
    (he : ∀ x, (e (A.2 x) : Fin C.1 → F) = C.2 (e x)) : W = ⊤ ∧ Similar A C := by
  have hW : W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_of A C W e, Module.finrank_fin_fun, h]
  subst hW
  refine ⟨rfl, ⟨e.trans (LinearEquiv.ofTop ⊤ rfl), fun x => ?_⟩⟩
  simp [he]

lemma char_self {F : Type} [Field F] (C : Operator F) : character C C = 1 := by
  unfold character
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · constructor
    rintro ⟨W, e, he⟩ ⟨W', e', he'⟩
    apply Subtype.ext
    show W = W'
    rw [(similar_of C C rfl W e he).1, (similar_of C C rfl W' e' he').1]
  · exact ⟨⟨⊤, (LinearEquiv.ofTop ⊤ rfl).symm, fun x => by simp⟩⟩

end OMA.Aux210611587

open OMA.S_arxiv_2106_11587 OMA.Aux210611587 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11587.main := by
  intro F _ _ I _ A B C r hdist hexp i
  classical
  have h := hexp (C i)
  have key : ∀ j, r j * (character (C j) (C i) : ℤ) = (if j = i then r i else 0)
      + (if (C j).1 < (C i).1 then r j * character (C j) (C i) else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [char_self]
    · rw [if_neg hji, zero_add]
      by_cases hlt : (C j).1 < (C i).1
      · rw [if_pos hlt]
      · rw [if_neg hlt]
        have : character (C j) (C i) = 0 := by
          rcases Nat.lt_or_eq_of_le (not_lt.mp hlt) with h1 | h1
          · exact char_zero_of_lt _ _ h1
          · unfold character
            exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨W, e, he⟩ =>
              hji (hdist j i (similar_of (C j) (C i) h1.symm W e he).2)⟩)
        rw [this]; simp
  rw [h, Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib]
  simp

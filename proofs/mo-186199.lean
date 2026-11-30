import OMAStatements.S_mo_186199
import Mathlib

namespace OMA.Aux186199
open OMA.S_mo_186199

variable {n : ℕ}

lemma le_bound (d : I n → I n → ℕ) (i j : I n) : d i j ≤ bound d := by
  unfold bound
  exact Finset.le_sup (f := fun p : I n × I n => d p.1 p.2) (Finset.mem_univ (i, j))

def toQ (d : I n → I n → ℕ) (v : {v : Board d // Admissible d v}) :
    Quotient (shiftSetoid d) :=
  Quotient.mk _ ⟨fun i => (v.1 i).val, v.2.1⟩

lemma toQ_inj (d : I n → I n → ℕ) : Function.Injective (toQ d) := by
  rintro ⟨v, hv, i0, hi0⟩ ⟨w, hw, j0, hj0⟩ h
  have h' : ∃ c : ℤ, ∀ i, ((v i).val : ℤ) = ((w i).val : ℤ) + c := Quotient.exact h
  obtain ⟨c, hc⟩ := h'
  have h1 := hc i0
  have h2 := hc j0
  rw [hi0] at h1
  rw [hj0] at h2
  push_cast at h1 h2
  have hc0 : c = 0 := by omega
  apply Subtype.ext
  funext i
  apply Fin.ext
  have := hc i
  show (v i).val = (w i).val
  omega

lemma toQ_surj (d : I n → I n → ℕ) : Function.Surjective (toQ d) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ t =>
    obtain ⟨t, ht⟩ := t
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ t ⟨(0 : I n), Finset.mem_univ _⟩
    have hmin : ∀ j, t i0 ≤ t j := fun j => hi0 j (Finset.mem_univ j)
    have hb : ∀ i, t i - t i0 < bound d + 1 := by
      intro i
      have := (ht i i0).1
      have := le_bound d i i0
      omega
    refine ⟨⟨fun i => ⟨t i - t i0, hb i⟩, ?_, i0, by simp⟩, ?_⟩
    · intro i j
      have := ht i j
      have := hmin i
      have := hmin j
      show t i - t i0 ≤ t j - t i0 + d i j ∧ t j - t i0 ≤ t i - t i0 + d i j
      omega
    · apply Quotient.sound
      refine ⟨-(t i0 : ℤ), fun i => ?_⟩
      have := hmin i
      show ((t i - t i0 : ℕ) : ℤ) = (t i : ℤ) + -(t i0 : ℤ)
      omega

end OMA.Aux186199

open OMA.S_mo_186199 OMA.Aux186199 in
theorem OMA.solution : type_of% @OMA.S_mo_186199.main := by
  intro n d _ _ _
  classical
  have e := Nat.card_congr (Equiv.ofBijective (toQ d) ⟨toQ_inj d, toQ_surj d⟩)
  rw [← e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold answer
  congr

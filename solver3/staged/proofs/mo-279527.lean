import OMAStatements.S_mo_279527
import Mathlib

open OMA.S_mo_279527 in
theorem OMA.solution : type_of% @OMA.S_mo_279527.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro w hw
    refine ⟨id, fun a b => ⟨b, rfl, ?_⟩⟩
    have h : ∀ b : Fin 4, pileWeight w id b = w b := by
      intro b
      simp [pileWeight]
    rw [h, h]
    simpa using hw a
  | succ n hn ih =>
    intro w hw
    obtain ⟨f, hf⟩ := ih (fun i => w i.castSucc) (fun i => hw _)
    obtain ⟨b0, -, hb0⟩ := Finset.exists_min_image Finset.univ
      (fun b => pileWeight (fun i => w i.castSucc) f b) ⟨0, Finset.mem_univ _⟩
    have key : ∀ b, pileWeight w (Fin.snoc (α := fun _ => Fin 4) f b0) b =
        pileWeight (fun i => w i.castSucc) f b + if b0 = b then w (Fin.last n) else 0 := by
      intro b
      unfold pileWeight
      rw [Fin.sum_univ_castSucc]
      simp
    have hnn : ∀ a, 0 ≤ (if b0 = a then w (Fin.last n) else 0) := by
      intro a
      split_ifs
      · exact hw _
      · exact le_rfl
    refine ⟨Fin.snoc (α := fun _ => Fin 4) f b0, fun a b => ?_⟩
    by_cases hb : b0 = b
    · subst hb
      refine ⟨Fin.last n, by simp, ?_⟩
      rw [key, key, if_pos rfl]
      have h1 := hb0 a (Finset.mem_univ a)
      have h2 := hnn a
      linarith
    · obtain ⟨c, hc, hle⟩ := hf a b
      refine ⟨c.castSucc, by simp [hc], ?_⟩
      rw [key, key, if_neg hb]
      have h2 := hnn a
      simp only [add_zero]
      linarith

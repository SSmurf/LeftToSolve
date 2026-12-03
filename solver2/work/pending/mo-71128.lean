import OMAStatements.S_mo_71128
import Mathlib

namespace OMA.Aux71128
open OMA.S_mo_71128

variable {S Op : Type} (step : S → Op → S) (time : S → Op → ℝ) (size : S → ℕ) (f : Op → ℕ → ℝ)

lemma run_append (s : S) (ops : List Op) (o : Op) :
    run step s (ops ++ [o]) = step (run step s ops) o := by
  induction ops generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, run]; exact ih _

lemma tt_append (s : S) (ops : List Op) (o : Op) :
    totalTime step time s (ops ++ [o])
      = totalTime step time s ops + time (run step s ops) o := by
  induction ops generalizing s with
  | nil => simp [totalTime, run]
  | cons a l ih => simp only [List.cons_append, totalTime, run]; rw [ih]; ring

lemma tb_append (s : S) (ops : List Op) (o : Op) :
    totalBound step size f s (ops ++ [o])
      = totalBound step size f s ops + f o (size (run step s ops)) := by
  induction ops generalizing s with
  | nil => simp [totalBound, run]
  | cons a l ih => simp only [List.cons_append, totalBound, run]; rw [ih]; ring

end OMA.Aux71128

open OMA.S_mo_71128 OMA.Aux71128 in
theorem OMA.solution : type_of% @OMA.S_mo_71128.main := by
  intro S Op s₀ step time size f C D H
  let V : S → Set ℝ := fun s => {x | ∃ ops : List Op, run step s₀ ops = s ∧
    x = C * totalBound step size f s₀ ops + D - totalTime step time s₀ ops}
  have hV : ∀ s, ∀ x ∈ V s, 0 ≤ x := by
    rintro s x ⟨ops, -, rfl⟩
    linarith [H ops]
  have hbdd : ∀ s, BddBelow (V s) := fun s => ⟨0, fun x hx => hV s x hx⟩
  refine ⟨fun s => sInf (V s), fun s => Real.sInf_nonneg (hV s), ?_, ?_⟩
  · apply csInf_le (hbdd s₀)
    exact ⟨[], rfl, by simp [totalBound, totalTime]⟩
  · intro ops o
    have hne : (V (run step s₀ ops)).Nonempty := ⟨_, ops, rfl, rfl⟩
    have key : sInf (V (step (run step s₀ ops) o))
        - (C * f o (size (run step s₀ ops)) - time (run step s₀ ops) o)
        ≤ sInf (V (run step s₀ ops)) := by
      apply le_csInf hne
      rintro x ⟨ops', hrun, rfl⟩
      have hmem : C * totalBound step size f s₀ (ops' ++ [o]) + D
          - totalTime step time s₀ (ops' ++ [o]) ∈ V (step (run step s₀ ops) o) :=
        ⟨ops' ++ [o], by rw [run_append, hrun], rfl⟩
      have := csInf_le (hbdd _) hmem
      rw [tt_append, tb_append, hrun] at this
      linarith
    show time _ o + (sInf _ - sInf _) ≤ _
    linarith

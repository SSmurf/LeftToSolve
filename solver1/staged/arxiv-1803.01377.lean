import OMAStatements.S_arxiv_1803_01377

open OMA.S_arxiv_1803_01377

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01377.main := by
  intro S A _ ⟨w0, hw0⟩ B _
  classical
  by_cases hbad : ∃ w : ℕ → FreeSemigroup A, ¬ Universal (S := S) w
  · obtain ⟨wb, hwb⟩ := hbad
    refine ⟨fun words => if Universal (S := S) words then w0 else wb, fun words => ?_⟩
    show Universal words ↔ Universal (if Universal (S := S) words then w0 else wb)
    by_cases hu : Universal (S := S) words
    · rw [if_pos hu]; exact ⟨fun _ => hw0, fun _ => hu⟩
    · rw [if_neg hu]; exact ⟨fun h => absurd h hu, fun h => absurd h hwb⟩
  · simp only [not_exists, not_not] at hbad
    have hsub : ∀ s t : S, s = t := by
      intro s t
      obtain ⟨eval, he⟩ := hbad (fun _ => w0 0) (fun n => if n = 0 then s else t)
      have h0 := he 0
      have h1 := he 1
      simp at h0 h1
      exact h0.symm.trans h1
    refine ⟨fun _ => w0, fun words => ⟨fun _ => hw0, fun _ => ?_⟩⟩
    intro values
    exact ⟨⟨fun _ => values 0, fun _ _ => hsub _ _⟩, fun n => hsub _ _⟩

import OMAStatements.S_arxiv_2311_03234

open OMA.S_arxiv_2311_03234

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_03234.main := by
  intro S _ hs R _ p n
  obtain ⟨σ, hσd⟩ : ∃ σ : S → S, ∀ s, σ s = ⟨s.val.image Neg.neg, hs s.val s.property⟩ :=
    ⟨_, fun _ => rfl⟩
  have hσ : ∀ s, σ (σ s) = s := by
    intro s
    apply Subtype.ext
    rw [hσd, hσd]
    simp only [Finset.image_image]
    have : (Neg.neg ∘ Neg.neg : ℤ → ℤ) = id := by funext x; simp
    rw [this, Finset.image_id]
  obtain ⟨τ, hτd⟩ : ∃ τ : (Fin n → S) → (Fin n → S), ∀ v i, τ v i = σ (v (Fin.rev i)) :=
    ⟨fun v i => σ (v (Fin.rev i)), fun _ _ => rfl⟩
  have hτ : Function.Involutive τ := by
    intro v; funext i; rw [hτd, hτd, Fin.rev_rev, hσ]
  have hexc : ∀ v : Fin n → S, IsExcursion v → IsExcursion (τ v) := by
    rintro v ⟨h, h0, hl, hnn, hstep⟩
    refine ⟨fun j => h (Fin.rev j), ?_, ?_, fun j => hnn _, fun i => ?_⟩
    · simpa using hl
    · simpa using h0
    · simp only [Fin.rev_succ, Fin.rev_castSucc]
      rw [hτd, hσd, ← neg_sub]
      exact Finset.mem_image_of_mem _ (hstep (Fin.rev i))
  have hexc' : ∀ v : Fin n → S, IsExcursion (τ v) ↔ IsExcursion v :=
    fun v => ⟨fun h => hτ v ▸ hexc _ h, hexc v⟩
  unfold excursionCoeff
  apply Fintype.sum_bijective τ hτ.bijective
  intro v
  try dsimp only
  by_cases hv : IsExcursion v
  · rw [if_pos hv, if_pos ((hexc' v).2 hv)]
    simp only [← hσd, hτd, hσ]
    exact (Fintype.prod_equiv Fin.revPerm _ _ (fun i => rfl)).symm
  · rw [if_neg hv, if_neg (fun h => hv ((hexc' v).1 h))]

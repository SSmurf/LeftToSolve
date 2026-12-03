import OMAStatements.S_arxiv_2605_24933

open OMA.S_arxiv_2605_24933

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_24933.main := by
  intro V _ _ G
  have hcard : ∀ C : PathCover G, (∑ i, C.length i) + C.count = Fintype.card V := by
    intro C
    have h1 := Fintype.card_congr C.vertices
    rw [Fintype.card_sigma] at h1
    simp only [Fintype.card_fin] at h1
    rw [← h1, Finset.sum_add_distrib]
    simp
  have C0 : PathCover G :=
    ⟨Fintype.card V, fun _ => 0,
      (Equiv.sigmaUnique (Fin (Fintype.card V)) (fun _ => Fin 1)).trans
        (Fintype.equivFin V).symm,
      fun i j => j.elim0⟩
  have hS : {p | ∃ C : PathCover G, p = C.count}.Nonempty := ⟨C0.count, C0, rfl⟩
  obtain ⟨Cm, hCm⟩ := Nat.sInf_mem hS
  have hpc : pathCoveringNumber G = Cm.count := hCm
  have hmin : ∀ C : PathCover G, pathCoveringNumber G ≤ C.count :=
    fun C => Nat.sInf_le ⟨C, rfl⟩
  unfold largestLinearForest
  apply IsGreatest.csSup_eq
  refine ⟨⟨Cm, ?_⟩, ?_⟩
  · have := hcard Cm
    rw [hpc]
    omega
  · rintro _ ⟨C, rfl⟩
    have := hcard C
    have := hmin C
    omega

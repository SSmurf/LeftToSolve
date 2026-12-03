import OMAStatements.S_arxiv_2306_10387
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2306_10387.main) := by
  intro h
  obtain ⟨⟨N, hN, F, hE, hc⟩, -⟩ := h 0 3 (by norm_num)
  obtain ⟨A, -, -, -, hinj⟩ := hE
  have h1 : F.card ≤ 1 := Finset.card_le_one.mpr (fun X hX Y hY => hinj X hX Y hY (by
    simp [OMA.S_arxiv_2306_10387.Base]))
  omega

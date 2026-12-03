import OMAStatements.S_mo_308423
import Mathlib

namespace OMA.S_mo_308423.Proof

open OMA.S_mo_308423

def G : SimpleGraph (Fin 3) := SimpleGraph.fromRel (fun a b : Fin 3 => a.val + 1 = b.val)

theorem tree_single (U : Finset (Fin 3)) (u : Fin 3) (hU : U = {u}) :
    ∃ T : SimpleGraph {x // x ∈ U}, T ≤ G.induce (↑U : Set (Fin 3)) ∧ T.IsTree := by
  subst hU
  refine ⟨⊥, bot_le, ?_⟩
  have hs : Subsingleton {x // x ∈ ({u} : Finset (Fin 3))} :=
    ⟨fun a b => Subtype.ext ((Finset.mem_singleton.1 a.2).trans (Finset.mem_singleton.1 b.2).symm)⟩
  have hn : Nonempty {x // x ∈ ({u} : Finset (Fin 3))} := ⟨⟨u, by simp⟩⟩
  refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun a b => ?_, hn⟩, SimpleGraph.isAcyclic_bot⟩
  rw [Subsingleton.elim a b]

theorem notInd : ¬ independent G {1} {0, 2} := by
  rintro ⟨U, V, hA, hB, hd, -, ⟨T, hT, htree⟩⟩
  have h1U : (1 : Fin 3) ∈ U := hA (by simp)
  have h0 : (0 : Fin 3) ∈ V := hB (by simp)
  have h2 : (2 : Fin 3) ∈ V := hB (by simp)
  have h1V : (1 : Fin 3) ∉ V := fun h => Finset.disjoint_left.1 hd h1U h
  obtain ⟨w⟩ := htree.connected.preconnected ⟨0, h0⟩ ⟨2, h2⟩
  obtain ⟨⟨x, hx⟩, hadj, -, -⟩ := w.exists_eq_cons_of_ne (by simp [Subtype.ext_iff])
  have hG : G.Adj 0 x := hT hadj
  simp only [G, SimpleGraph.fromRel_adj] at hG
  fin_cases x
  · simp at hG
  · exact h1V hx
  · simp at hG

end OMA.S_mo_308423.Proof

open OMA.S_mo_308423 OMA.S_mo_308423.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_308423.main := by
  refine ⟨3, G, {1}, {0, 2}, by decide, notInd, ?_⟩
  intro A' hA' B' hB' hcard
  have hA1 : A'.card ≤ 1 := by simpa using Finset.card_le_card hA'
  obtain ⟨b, hb, hBb⟩ : ∃ b : Fin 3, b ≠ 1 ∧ B' ⊆ {b} := by
    rcases Nat.lt_or_ge B'.card 1 with h | h
    · have h0 : B' = ∅ := Finset.card_eq_zero.1 (by omega)
      exact ⟨0, by decide, by simp [h0]⟩
    · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (by omega : B'.card = 1)
      refine ⟨b, ?_, by rw [hb]⟩
      have hmem : b ∈ ({0, 2} : Finset (Fin 3)) := hB' (by rw [hb]; simp)
      intro h
      subst h
      exact absurd hmem (by decide)
  exact ⟨{1}, {b}, hA', hBb, Finset.disjoint_singleton.2 (Ne.symm hb),
    tree_single _ 1 rfl, tree_single _ b rfl⟩

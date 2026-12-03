import OMAStatements.S_mo_204320
import Mathlib

namespace OMA.S_mo_204320.Proof
open OMA.S_mo_204320

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_cut (S : Finset V) (a b : V) :
    s(a, b) ∈ cut G S ↔ G.Adj a b ∧ ((a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S)) := by
  unfold cut
  rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨hadj, a', ha', b', hb', heq⟩
    refine ⟨hadj, ?_⟩
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha', hb'⟩
    · exact Or.inr ⟨ha', hb'⟩
  · rintro ⟨hadj, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · exact ⟨hadj, a, ha, b, hb, rfl⟩
    · exact ⟨hadj, b, hb, a, ha, Sym2.eq_swap⟩

theorem cut_symmDiff (S T : Finset V) : cut G (symmDiff S T) = symmDiff (cut G S) (cut G T) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Finset.mem_symmDiff, mem_cut]
    tauto

theorem card_symmDiff' {α : Type} [DecidableEq α] (X Y : Finset α) :
    (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  have h1 := Finset.card_sdiff_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at h2
  have h3 : (symmDiff X Y).card = (X \ Y).card + (Y \ X).card := by
    rw [symmDiff_def]
    exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  omega

theorem inter_symmDiff' {α : Type} [DecidableEq α] (X Y : Finset α) :
    X ∩ symmDiff X Y = X \ Y := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]
  tauto

end OMA.S_mo_204320.Proof

open OMA.S_mo_204320 OMA.S_mo_204320.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_204320.main := by
  intro V _ _ G _ S
  constructor
  · intro hmax T
    have h1 := hmax (symmDiff S T)
    rw [cut_symmDiff] at h1
    have h2 := card_symmDiff' (cut G S) (cut G T)
    omega
  · intro h S'
    have h1 := h (symmDiff S S')
    rw [cut_symmDiff, inter_symmDiff'] at h1
    have h2 := card_symmDiff' (cut G S) (cut G S')
    have h3 := Finset.card_sdiff_add_card_inter (cut G S) (cut G S')
    omega

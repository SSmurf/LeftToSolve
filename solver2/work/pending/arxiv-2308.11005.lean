import OMAStatements.S_arxiv_2308_11005
import Mathlib

namespace OMA.Aux230811005

open OMA.S_arxiv_2308_11005

lemma entropic_aux : ∀ a b c d e f g h i : ZMod 4,
    (a - b + c) - (d - e + f) + (g - h + i) = (a - d + g) - (b - e + h) + (c - f + i) := by
  intros
  ring

/-- The Dehn tribracket on `ℤ/4`. -/
def T4 : Table 4 where
  op := fun a b c => a - b + c
  forward := fun a b d => d + b - a
  backward := fun a c d => a + c - d
  latin₁ := by decide
  forward_spec := by decide
  backward_spec := by decide
  reidemeister := by decide
  entropic := entropic_aux

/-- The second braid word. -/
def w2 : Word 2 := [(0, true), (0, true), (1, true), (1, true)]

lemma hco : ∀ α β : Fin 4, T4.op α β α = β → ∃ γ, T4.op γ α γ = β := by decide

lemma hno' : ∀ z0 z1 z2 z3 : Fin 4,
    w2.foldl (cross T4) ![z0, z1, z2, z3] = ![z0, z1, z2, z3] →
      ¬ ∀ j : Fin 4, T4.op ((![z0, z1, z2, z3] : Row 4 2) j) ((fun _ => 0 : Row 4 2) j)
        ((![z0, z1, z2, z3] : Row 4 2) j) = (![0, 0, 2, 0] : Row 4 2) j := by
  decide +kernel

lemma hno (z : Row 4 2) (hz : z ∈ colorings T4 w2) :
    ¬ graph T4 z (fun _ => 0) z ![0, 0, 2, 0] := by
  have hz' : z = ![z 0, z 1, z 2, z 3] := by
    ext i
    fin_cases i <;> rfl
  rw [colorings, Finset.mem_filter] at hz
  rw [hz']
  apply hno' (z 0) (z 1) (z 2) (z 3)
  rw [← hz']
  exact hz.2

lemma mem_a : (fun _ => 0 : Row 4 2) ∈ colorings T4 w2 := by
  rw [colorings, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by decide⟩

lemma mem_b : (![0, 0, 2, 0] : Row 4 2) ∈ colorings T4 w2 := by
  rw [colorings, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by decide⟩

lemma graph_ab : graph T4 (fun _ => 0 : Row 4 2) ![0, 0, 2, 0] (fun _ => 0) ![0, 0, 2, 0] := by
  have h : ∀ j : Fin 4, T4.op ((fun _ => 0 : Row 4 2) j) ((![0, 0, 2, 0] : Row 4 2) j)
      ((fun _ => 0 : Row 4 2) j) = (![0, 0, 2, 0] : Row 4 2) j := by decide
  exact h

lemma card_v : (colorings T4 ([] : Word 1)).card = 64 := by
  have : colorings T4 ([] : Word 1) = Finset.univ := by
    rw [colorings]
    exact Finset.filter_true_of_mem fun r _ => rfl
  rw [this, Finset.card_univ]
  simp [Row]

lemma card_w : (colorings T4 w2).card = 64 := by
  decide +kernel

end OMA.Aux230811005

open OMA.Aux230811005 OMA.S_arxiv_2308_11005 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11005.main := by
  refine ⟨4, T4, 1, 2, [], w2, by rw [card_v, card_w], ?_⟩
  rintro ⟨e, he⟩
  let a' : ↥(colorings T4 w2) := ⟨fun _ => 0, mem_a⟩
  let b' : ↥(colorings T4 w2) := ⟨![0, 0, 2, 0], mem_b⟩
  have hg : graph T4 (e.symm a').val (e.symm b').val (e.symm a').val (e.symm b').val := by
    rw [he]
    simp only [Equiv.apply_symm_apply]
    exact graph_ab
  choose y hy using fun j => hco ((e.symm a').val j) ((e.symm b').val j) (hg j)
  have hymem : y ∈ colorings T4 ([] : Word 1) := by
    rw [colorings, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩
  have hgy : graph T4 y (e.symm a').val y (e.symm b').val := hy
  have hgy' := (he ⟨y, hymem⟩ (e.symm a') ⟨y, hymem⟩ (e.symm b')).1 hgy
  simp only [Equiv.apply_symm_apply] at hgy'
  exact hno _ (e ⟨y, hymem⟩).2 hgy'

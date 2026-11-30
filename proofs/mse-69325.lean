import OMAStatements.S_mse_69325
import Mathlib

namespace OMA.Aux69325
open OMA.S_mse_69325

def plane : Option (ZMod 5) → Golfer → ZMod 5
  | none, p => p.1
  | some m, p => p.2 - m * p.1

lemma plane_valid : valid plane := by
  unfold valid
  decide +kernel

end OMA.Aux69325

theorem OMA.solution : type_of% @OMA.S_mse_69325.main := by
  refine ⟨⟨OMA.Aux69325.plane, OMA.Aux69325.plane_valid⟩, ?_⟩
  intro D _ g hg
  classical
  obtain ⟨h1, h2⟩ := hg
  let p0 : OMA.S_mse_69325.Golfer := (0, 0)
  let P : D → Finset OMA.S_mse_69325.Golfer := fun d =>
    (Finset.univ.filter fun q => g d q = g d p0).erase p0
  have hcard : ∀ d, (P d).card = 4 := by
    intro d
    rw [Finset.card_erase_of_mem (by simp), h1 d (g d p0)]
  have hdisj : ∀ d ∈ (Finset.univ : Finset D), ∀ e ∈ (Finset.univ : Finset D), d ≠ e →
      Disjoint (P d) (P e) := by
    intro d _ e _ hde
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [P, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hq hq'
    exact hq.1 (h2 d e hde q p0 hq.2 hq'.2)
  have hU : (Finset.univ.biUnion P).card = 4 * Fintype.card D := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun d _ => hcard d)]
    simp [mul_comm]
  have hsub : Finset.univ.biUnion P ⊆ (Finset.univ : Finset OMA.S_mse_69325.Golfer).erase p0 := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨d, _, hq⟩ := hq
    simp only [P, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp [hq.1]
  have := Finset.card_le_card hsub
  rw [hU, Finset.card_erase_of_mem (Finset.mem_univ _)] at this
  have h25 : (Finset.univ : Finset OMA.S_mse_69325.Golfer).card = 25 := by decide +kernel
  omega

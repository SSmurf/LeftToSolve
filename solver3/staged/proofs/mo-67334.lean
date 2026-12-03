import OMAStatements.S_mo_67334
import Mathlib

open OMA.S_mo_67334 in
theorem OMA.solution : type_of% @OMA.S_mo_67334.main := by
  refine ⟨by decide, by unfold CoversPairs V; decide, ?_, by unfold CoversPairs V; decide⟩
  intro F hF hcov
  by_contra hlt
  rw [not_le] at hlt
  have hV : V.card = 8 := by decide
  have hT : ∀ x ∈ V, 2 ≤ (F.filter (fun b => x ∈ b)).card := by
    intro x hx
    have hsub : V.erase x ⊆ (F.filter (fun b => x ∈ b)).biUnion (fun b => b.erase x) := by
      intro y hy
      rw [Finset.mem_erase] at hy
      obtain ⟨b, hb, hxb, hyb⟩ := hcov x hx y hy.2 (Ne.symm hy.1)
      rw [Finset.mem_biUnion]
      exact ⟨b, Finset.mem_filter.2 ⟨hb, hxb⟩, Finset.mem_erase.2 ⟨hy.1, hyb⟩⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := F.filter (fun b => x ∈ b)) (t := fun b => b.erase x)
    have h3 : ∑ b ∈ F.filter (fun b => x ∈ b), (b.erase x).card =
        ∑ b ∈ F.filter (fun b => x ∈ b), 4 := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.mem_filter] at hb
      rw [Finset.card_erase_of_mem hb.2, (hF b hb.1).1]
    have h4 : (V.erase x).card = 7 := by rw [Finset.card_erase_of_mem hx, hV]
    rw [h3, Finset.sum_const, smul_eq_mul] at h2
    omega
  have hsum : ∑ b ∈ F, b.card = ∑ x ∈ V, (F.filter (fun b => x ∈ b)).card := by
    have h : ∀ b ∈ F, b.card = ∑ x ∈ V, if x ∈ b then 1 else 0 := by
      intro b hb
      rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.inter_eq_right.2 (hF b hb).2]
    rw [Finset.sum_congr rfl h, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.card_filter]
  have h5 : ∑ b ∈ F, b.card = 5 * F.card := by
    rw [Finset.sum_congr rfl (fun b hb => (hF b hb).1), Finset.sum_const, smul_eq_mul, mul_comm]
  have h6 : ∑ _x ∈ V, 2 ≤ ∑ x ∈ V, (F.filter (fun b => x ∈ b)).card := Finset.sum_le_sum hT
  rw [Finset.sum_const, smul_eq_mul, hV] at h6
  omega

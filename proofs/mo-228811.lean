import OMAStatements.S_mo_228811
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228811.main := by
  intro α R _ _ _ π1 X
  constructor
  · simp only [OMA.S_mo_228811.generalizedCycleIndex, OMA.S_mo_228811.cycleIndexEval,
      OMA.S_mo_228811.numCycles, Finset.univ_unique, Finset.prod_singleton]
    rw [← Equiv.sum_comp (Equiv.mulRight π1) (fun σ : Equiv.Perm α => (σ.cycleType.map fun _ : ℕ => X).prod)]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [Multiset.map_const', Multiset.prod_replicate]
  · intro π2 c1 c2
    constructor
    · intro π π' h
      have h1 : π.1 * π1 = π'.1 * π1 := congrArg (fun x => x.1.1) h
      exact Subtype.ext (mul_right_cancel h1)
    · rintro ⟨⟨ρ1, ρ2⟩, h1, h2, h3⟩
      have e1 : ρ1 * π1⁻¹ * π1 = ρ1 := by group
      have e2 : ρ1 * π1⁻¹ * π2 = ρ2 := by
        have h3' : ρ1⁻¹ * ρ2 = π1⁻¹ * π2 := h3
        rw [mul_assoc, ← h3']; group
      refine ⟨⟨ρ1 * π1⁻¹, by rw [e1]; exact h1, by rw [e2]; exact h2⟩, ?_⟩
      apply Subtype.ext
      exact Prod.ext e1 e2

import OMAStatements.S_arxiv_2308_02186
import Mathlib

open OMA.S_arxiv_2308_02186 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02186.main := by
  intro M w hw _ p l hp hpl hlM
  have hsplit : partialSum w l = partialSum w p + ∑ i ∈ Finset.Ioc p l, w i := by
    unfold partialSum
    have h1 : ∀ i : ℕ, Finset.Icc 1 i = Finset.Ioc 0 i := fun i => by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [h1, h1, Finset.sum_Ioc_consecutive _ (Nat.zero_le p) hpl.le]
  have hs : 0 < ∑ i ∈ Finset.Ioc p l, w i := by
    apply Finset.sum_pos
    · intro i hi
      rw [Finset.mem_Ioc] at hi
      exact hw i (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    · exact ⟨l, Finset.mem_Ioc.2 ⟨hpl, le_refl _⟩⟩
  generalize (∑ i ∈ Finset.Ioc p l, w i) = s at *
  unfold μ u
  rw [hsplit]
  generalize partialSum w p = P at *
  have hfl : ⌊P⌋ = ⌊P + s⌋ ↔ s < 1 - Int.fract P := by
    rw [eq_comm, Int.floor_eq_iff]
    have := Int.self_sub_floor P
    have := Int.floor_le P
    constructor
    · rintro ⟨-, h2⟩
      linarith
    · intro h2
      exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [add_lt_add_iff_right, Int.lt_iff_add_one_le, Int.le_floor]
    have := Int.self_sub_floor P
    push_cast
    constructor <;> intro h <;> linarith
  · rw [add_left_inj]
    exact hfl
  · rw [add_left_inj]
    constructor
    · intro h
      rw [← Int.self_sub_floor, ← Int.self_sub_floor, h]
      ring
    · intro h
      rw [← Int.self_sub_floor, ← Int.self_sub_floor] at h
      have : (⌊P⌋ : ℝ) = ⌊P + s⌋ := by linarith
      exact_mod_cast this

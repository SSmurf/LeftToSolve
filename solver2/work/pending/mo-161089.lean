import OMAStatements.S_mo_161089
import Mathlib

open Matrix OMA.S_mo_161089 in
theorem OMA.solution : type_of% @OMA.S_mo_161089.main := by
  intro a ha p hp
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have B0 : (p ᵥ* B) 0 = p 1 + p 2 := by
    simp [vecMul, dotProduct, Fin.sum_univ_three, B]
  have B1 : (p ᵥ* B) 1 = p 0 + p 2 := by
    simp [vecMul, dotProduct, Fin.sum_univ_three, B]
  have B2 : (p ᵥ* B) 2 = p 0 + p 1 := by
    simp [vecMul, dotProduct, Fin.sum_univ_three, B]
  have A0 : (p ᵥ* A a) 0 = 0 := by
    simp [vecMul, dotProduct, Fin.sum_univ_three, A]
  have A1 : (p ᵥ* A a) 1 = p 0 * a := by
    simp [vecMul, dotProduct, Fin.sum_univ_three, A]
  have A2 : (p ᵥ* A a) 2 = 0 := by
    simp [vecMul, dotProduct, Fin.sum_univ_three, A]
  constructor
  · intro h
    have e0 := h 0
    have e1 := h 1
    have e2 := h 2
    rw [B0, A0] at e0
    rw [B1, A1] at e1
    rw [B2, A2] at e2
    have hp0 : p 0 = 0 := by
      by_contra hne
      have hpos : 0 < p 0 := lt_of_le_of_ne h0 (Ne.symm hne)
      have hs : p 1 + p 2 = 0 := by
        rcases mul_eq_zero.mp e0 with h | h
        · exact absurd h hne
        · exact h
      have hp1 : p 1 = 0 := by linarith
      rw [hp1, zero_mul] at e1
      have : 0 < p 0 * a := mul_pos hpos ha
      linarith
    refine ⟨hp0, ?_⟩
    rw [hp0, zero_add, zero_mul] at e1
    exact mul_eq_zero.mp e1
  · rintro ⟨hp0, h12⟩
    have h12' : p 1 * p 2 = 0 := mul_eq_zero.mpr h12
    intro i
    fin_cases i
    · show p 0 * (p ᵥ* B) 0 = (p ᵥ* A a) 0
      rw [B0, A0, hp0, zero_mul]
    · show p 1 * (p ᵥ* B) 1 = (p ᵥ* A a) 1
      rw [B1, A1, hp0, zero_add, zero_mul]
      exact h12'
    · show p 2 * (p ᵥ* B) 2 = (p ᵥ* A a) 2
      rw [B2, A2, hp0, zero_add, mul_comm]
      exact h12'

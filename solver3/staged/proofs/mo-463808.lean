import OMAStatements.S_mo_463808
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_463808.main := by
  intro n d B C hB _ _ μ hμ
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal d with hD
  set M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks D B Cᴴ (-Dᴴ) with hM'
  set U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 0 1 (-1) 0 with hU
  set V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 0 (-1) 1 0 with hV
  have hUV : U * V = 1 := by
    rw [hU, hV, fromBlocks_multiply, ← fromBlocks_one]
    simp
  have hVU : V * U = 1 := by
    rw [hU, hV, fromBlocks_multiply, ← fromBlocks_one]
    simp
  let u : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ˣ := ⟨U, V, hUV, hVU⟩
  have hconj : fromBlocks D B C (-Dᴴ) = (u : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * (-M'ᴴ)
      * ((u⁻¹ : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ˣ) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
    change _ = U * (-M'ᴴ) * V
    rw [hM', fromBlocks_conjTranspose, fromBlocks_neg, hU, hV, fromBlocks_multiply,
      fromBlocks_multiply]
    simp [hB]
  rw [hconj, spectrum.units_conjugate, ← spectrum.neg_eq, Set.mem_neg] at hμ
  have h2 : star (-μ) ∈ spectrum ℂ M' := by
    have := spectrum.map_star (R := ℂ) M'
    rw [← star_eq_conjTranspose] at hμ
    rw [this] at hμ
    exact hμ
  simpa using h2

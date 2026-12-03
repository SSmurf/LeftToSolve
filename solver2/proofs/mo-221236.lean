import OMAStatements.S_mo_221236
import Mathlib

open Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_221236.main := by
  intro κ _
  by_contra h
  have h' := not_lt.mp h
  obtain ⟨S, hS, hcard⟩ := Order.exists_cof_eq (κ → ℕ)
  rw [← hcard] at h'
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp h'
  obtain ⟨y0, hy0, -⟩ := hS (fun _ => 0)
  haveI : Nonempty S := ⟨⟨y0, hy0⟩⟩
  obtain ⟨y, hyS, hfy⟩ := hS (fun x => ((Function.invFun g x : S) : κ → ℕ) x + 1)
  have hinv : Function.invFun g (g ⟨y, hyS⟩) = ⟨y, hyS⟩ := Function.leftInverse_invFun g.injective _
  have h1 := hfy (g ⟨y, hyS⟩)
  simp only [hinv] at h1
  omega

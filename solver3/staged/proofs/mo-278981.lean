import OMAStatements.S_mo_278981
import Mathlib

open OMA.S_mo_278981 in
theorem OMA.solution : type_of% @OMA.S_mo_278981.main := by
  intro m H hH
  have him : H.det.im = 0 := by
    have h := Matrix.det_conjTranspose H
    rw [hH.eq] at h
    exact Complex.conj_eq_iff_im.1 h.symm
  refine ⟨him, ?_⟩
  let f : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ :=
    (Algebra.leftMulMatrix Complex.basisOneI).toRingHom
  have hf : ∀ z, f z = !![z.re, -z.im; z.im, z.re] := fun z =>
    Algebra.leftMulMatrix_complex z
  have key : Hreal H = (H.map f).comp (Fin m) (Fin m) (Fin 2) (Fin 2) ℝ := by
    ext p q
    simp only [Hreal, Matrix.comp_apply, Matrix.map_apply, hf]
    rfl
  rw [key, ← Matrix.det_det, hf, Matrix.det_fin_two_of, him]
  ring

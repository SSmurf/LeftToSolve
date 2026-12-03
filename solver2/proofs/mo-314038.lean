import OMAStatements.S_mo_314038
import Mathlib

namespace OMA.Aux314038

open OMA.S_mo_314038 Matrix

def mk (x y z : ℝ) : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![1, x, z; 0, 1, y; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

lemma mk_01 (x y z : ℝ) : (mk x y z) 0 1 = x := by simp [mk]
lemma mk_12 (x y z : ℝ) : (mk x y z) 1 2 = y := by simp [mk]
lemma mk_02 (x y z : ℝ) : (mk x y z) 0 2 = z := by simp [mk]

lemma inG_mk (x y z : ℝ) : InG (mk x y z) := by
  simp [InG, mk]

lemma eq_mk (A : Matrix.SpecialLinearGroup (Fin 3) ℝ) (h : InG A) :
    A = mk (A 0 1) (A 1 2) (A 0 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk, h1, h2, h3, h4, h5, h6]

lemma mk_mul (x y z x' y' z' : ℝ) :
    mk x y z * mk x' y' z' = mk (x + x') (y + y') (z + z' + x * y') := by
  apply Subtype.ext
  show (!![1, x, z; 0, 1, y; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) *
      !![1, x', z'; 0, 1, y'; 0, 0, 1] = !![1, x + x', z + z' + x * y'; 0, 1, y + y'; 0, 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma inH_eq (h : Matrix.SpecialLinearGroup (Fin 3) ℝ) (hh : InH h) : h = mk 0 0 (h 0 2) := by
  obtain ⟨hG, h1, h2⟩ := hh
  have := eq_mk h hG
  rw [h1, h2] at this
  exact this

lemma inH_mk (z : ℝ) : InH (mk 0 0 z) :=
  ⟨inG_mk _ _ _, mk_01 _ _ _, mk_12 _ _ _⟩

end OMA.Aux314038

open OMA.Aux314038 OMA.S_mo_314038 in
theorem OMA.solution : type_of% @OMA.S_mo_314038.main := by
  refine ⟨⟨fun p => mk p.1 p.2 0, ?_, fun p => inG_mk _ _ _, ?_⟩, ?_⟩
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [mk] <;> fun_prop
  · intro g hg
    refine ⟨(g 0 1, g 1 2), ⟨mk 0 0 (g 0 2), inH_mk _, ?_⟩, ?_⟩
    · show g = mk (g 0 1) (g 1 2) 0 * mk 0 0 (g 0 2)
      rw [mk_mul]
      simp only [add_zero, zero_add, mul_zero]
      exact eq_mk g hg
    · rintro ⟨q1, q2⟩ ⟨h, hh, he⟩
      have he' : g = mk q1 q2 0 * h := he
      rw [inH_eq h hh, mk_mul] at he'
      have e1 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ => A 0 1) he'
      have e2 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ => A 1 2) he'
      simp only [mk_01, mk_12, add_zero] at e1 e2
      rw [e1, e2]
  · rintro ⟨K, hK1, hK2, hK3⟩
    obtain ⟨k1, hk1, h1, hh1, he1⟩ := hK3 (mk 1 0 0) (inG_mk _ _ _)
    obtain ⟨k2, hk2, h2, hh2, he2⟩ := hK3 (mk 0 1 0) (inG_mk _ _ _)
    have hk1' := eq_mk k1 (hK1 k1 hk1)
    have hk2' := eq_mk k2 (hK1 k2 hk2)
    rw [hk1', inH_eq h1 hh1, mk_mul] at he1
    rw [hk2', inH_eq h2 hh2, mk_mul] at he2
    have a1 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ => A 0 1) he1
    have a2 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ => A 1 2) he1
    have b1 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ => A 0 1) he2
    have b2 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ => A 1 2) he2
    simp only [mk_01, mk_12, add_zero] at a1 a2 b1 b2
    rw [← a1, ← a2] at hk1'
    rw [← b1, ← b2] at hk2'
    have hmem : k1 * k2 * (k2 * k1)⁻¹ ∈ K := K.mul_mem (K.mul_mem hk1 hk2) (K.inv_mem (K.mul_mem hk2 hk1))
    have hc : k1 * k2 * (k2 * k1)⁻¹ = mk 0 0 1 := by
      rw [mul_inv_eq_iff_eq_mul, hk1', hk2', mk_mul, mk_mul, mk_mul]
      congr 1 <;> ring
    rw [hc] at hmem
    have h3 := hK2 _ hmem (inH_mk 1)
    have h4 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ => A 0 2) h3
    simp only [mk_02] at h4
    simp at h4

import OMAStatements.S_mo_286132
import Mathlib

namespace OMA.Aux286132

open OMA.S_mo_286132

/-- `-1` times the identity point plus `2` times the swap point. -/
def M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun r s =>
    if r.1 = r.2 ∧ s.1 = s.2 then -1 else if r.1 ≠ r.2 ∧ s.1 ≠ s.2 then 2 else 0

lemma M_apply (r s : Fin 2 × Fin 2) :
    M r s = if r.1 = r.2 ∧ s.1 = s.2 then -1 else if r.1 ≠ r.2 ∧ s.1 ≠ s.2 then 2 else 0 := rfl

lemma listed : ListedEquations 2 M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [M_apply, Fin.sum_univ_two] <;> norm_num
  · intro i a b hab
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [M_apply]
  · intro i j hij k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [M_apply]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [M_apply, Fin.sum_univ_two] <;> norm_num
  · intro i j hij p
    fin_cases i <;> fin_cases j <;> fin_cases p <;> simp_all [M_apply, Fin.sum_univ_two]
  · ext r s
    rw [Matrix.transpose_apply, M_apply, M_apply]
    simp only [and_comm]

lemma not_hull : M ∉ convexHull ℝ (Set.range (permPoint 2)) := by
  intro h
  have hsub : convexHull ℝ (Set.range (permPoint 2)) ⊆
      {N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ | 0 ≤ N (0, 0) (0, 0)} := by
    apply convexHull_min
    · rintro _ ⟨σ, rfl⟩
      change (0 : ℝ) ≤ permPoint 2 σ (0, 0) (0, 0)
      unfold permPoint
      simp only [Matrix.of_apply]
      split_ifs <;> norm_num
    · intro x hx y hy a b ha hb _
      change (0 : ℝ) ≤ (a • x + b • y) (0, 0) (0, 0)
      have hx' : (0 : ℝ) ≤ x (0, 0) (0, 0) := hx
      have hy' : (0 : ℝ) ≤ y (0, 0) (0, 0) := hy
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      positivity
  have h2 : (0 : ℝ) ≤ M (0, 0) (0, 0) := hsub h
  rw [M_apply] at h2
  norm_num at h2

end OMA.Aux286132

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286132.main) := by
  intro h
  exact OMA.Aux286132.not_hull (h 2 OMA.Aux286132.M OMA.Aux286132.listed)

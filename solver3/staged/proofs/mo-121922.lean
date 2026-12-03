import OMAStatements.S_mo_121922
import Mathlib

namespace OMA.S_mo_121922.Proof

lemma mix_le {n : ℕ} (L : Joint n → ℝ)
    (hL : ∀ (x y : Joint n) (a b : ℝ), L (a • x + b • y) = a * L x + b * L y)
    (hc : Continuous L) (hp : ∀ p ∈ stdSimplex ℝ (Fin n), 0 ≤ L (productLaw p)) :
    ∀ P ∈ mixtures n, 0 ≤ L P := by
  intro P hP
  have hsub : convexHull ℝ (productLaw '' stdSimplex ℝ (Fin n)) ⊆ {P | 0 ≤ L P} := by
    apply convexHull_min
    · rintro _ ⟨p, hp', rfl⟩
      exact hp p hp'
    · intro x hx y hy a b ha hb _
      change 0 ≤ L (a • x + b • y)
      rw [hL]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hcl : IsClosed {P : Joint n | 0 ≤ L P} := isClosed_le continuous_const hc
  exact closure_minimal hsub hcl hP

lemma cyc5 (x0 x1 x2 x3 x4 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (h4 : 0 ≤ x4) :
    4 * (x0 * x1 + x1 * x2 + x2 * x3 + x3 * x4 + x4 * x0) ≤ (x0 + x1 + x2 + x3 + x4) ^ 2 := by
  by_cases c4 : x4 ≤ x3
  · nlinarith [sq_nonneg (x0 + x2 + x4 - x1 - x3), mul_nonneg h0 (sub_nonneg.2 c4),
      mul_nonneg h4 h1]
  by_cases c0 : x0 ≤ x4
  · nlinarith [sq_nonneg (x1 + x3 + x0 - x2 - x4), mul_nonneg h1 (sub_nonneg.2 c0),
      mul_nonneg h0 h2]
  by_cases c1 : x1 ≤ x0
  · nlinarith [sq_nonneg (x2 + x4 + x1 - x3 - x0), mul_nonneg h2 (sub_nonneg.2 c1),
      mul_nonneg h1 h3]
  by_cases c2 : x2 ≤ x1
  · nlinarith [sq_nonneg (x3 + x0 + x2 - x4 - x1), mul_nonneg h3 (sub_nonneg.2 c2),
      mul_nonneg h2 h4]
  by_cases c3 : x3 ≤ x2
  · nlinarith [sq_nonneg (x4 + x1 + x3 - x0 - x2), mul_nonneg h4 (sub_nonneg.2 c3),
      mul_nonneg h3 h0]
  linarith

lemma part1 (n : ℕ) (P : Joint n) (hP : P ∈ mixtures n) (h : Fin n → ℝ) :
    0 ≤ expectation P h := by
  refine mix_le (fun P => expectation P h) ?_ ?_ ?_ P hP
  · intro x y a b
    simp only [expectation]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply (i, j))
  · intro p _
    have e : expectation (productLaw p) h = (∑ i, h i * p i) * (∑ j, h j * p j) := by
      rw [Finset.sum_mul_sum]
      simp only [expectation, productLaw]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    exact mul_self_nonneg _

lemma part2 (P : Joint 5) (hP : P ∈ mixtures 5) : 0 ≤ cycleGap P := by
  refine mix_le cycleGap ?_ ?_ ?_ P hP
  · intro x y a b
    simp only [cycleGap, Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · unfold cycleGap
    fun_prop
  · intro p hp
    have h := cyc5 (p 0) (p 1) (p 2) (p 3) (p 4) (hp.1 0) (hp.1 1) (hp.1 2) (hp.1 3) (hp.1 4)
    simp only [cycleGap, productLaw, Fin.sum_univ_five]
    nlinarith [h]

def v : Fin 5 → ℝ := ![3, 1, -2, -2, 1]

def w : Fin 5 → ℝ := ![0, 3, 2, -2, -3]

noncomputable def P0 : Joint 5 := fun ij => (v ij.1 * v ij.2 + w ij.1 * w ij.2 + 8) / 201

lemma gap0 : cycleGap P0 < 0 := by
  simp [cycleGap, P0, v, w, Fin.sum_univ_five]
  norm_num

end OMA.S_mo_121922.Proof

open OMA.S_mo_121922 OMA.S_mo_121922.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_121922.main := by
  refine ⟨part1, part2, P0, ⟨?_, ?_, ?_⟩, ?_, gap0, fun h => absurd (part2 P0 h) (not_le.2 gap0)⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [P0, v, w]
  · intro i j
    simp only [P0]
    ring
  · simp [P0, v, w, Fin.sum_univ_five]
    norm_num
  · intro h
    simp only [expectation, P0, v, w, Fin.sum_univ_five]
    simp
    nlinarith [sq_nonneg (3 * h 0 + h 1 - 2 * h 2 - 2 * h 3 + h 4),
      sq_nonneg (3 * h 1 + 2 * h 2 - 2 * h 3 - 3 * h 4), sq_nonneg (h 0 + h 1 + h 2 + h 3 + h 4)]

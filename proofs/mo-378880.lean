import OMAStatements.S_mo_378880
import Mathlib

namespace OMA.Aux378880
open OMA.S_mo_378880

def T : Set (Fin 3 → ℝ) := {x | -1 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1}

theorem T_convex : Convex ℝ T := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨g1, g2, g3, g4⟩ := hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith

theorem hull_sub_T : convexHull ℝ (Set.range vert) ⊆ T := by
  apply convexHull_min _ T_convex
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp [T, vert] <;> norm_num

theorem plane_convex : Convex ℝ {x : Fin 3 → ℝ | x 0 + x 1 + x 2 = 0} := by
  intro x hx y hy a b ha hb hab
  have hx' : x 0 + x 1 + x 2 = 0 := hx
  have hy' : y 0 + y 1 + y 2 = 0 := hy
  show (a • x + b • y) 0 + (a • x + b • y) 1 + (a • x + b • y) 2 = 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination a * hx' + b * hy'

theorem comb (w : Fin 4 → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    ∑ i, w i • vert i ∈ convexHull ℝ (Set.range vert) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) h1
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

theorem memA : (![-1, 0, 1] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range vert) := by
  have h := comb ![0, 1 / 2, 1 / 2, 0] (by intro i; fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_four]; norm_num)
  have e : (![-1, 0, 1] : Fin 3 → ℝ) = ∑ i, (![0, 1 / 2, 1 / 2, 0] : Fin 4 → ℝ) i • vert i := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_four, vert] <;> norm_num
  rw [e]; exact h

theorem memB : (![-1, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range vert) := by
  have h := comb ![0, 3 / 4, 0, 1 / 4] (by intro i; fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_four]; norm_num)
  have e : (![-1, 1 / 2, 1 / 2] : Fin 3 → ℝ)
      = ∑ i, (![0, 3 / 4, 0, 1 / 4] : Fin 4 → ℝ) i • vert i := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_four, vert] <;> norm_num
  rw [e]; exact h

theorem memC : (![-1 / 2, -1 / 2, 1] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range vert) := by
  have h := comb ![1 / 4, 0, 3 / 4, 0] (by intro i; fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_four]; norm_num)
  have e : (![-1 / 2, -1 / 2, 1] : Fin 3 → ℝ)
      = ∑ i, (![1 / 4, 0, 3 / 4, 0] : Fin 4 → ℝ) i • vert i := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_four, vert] <;> norm_num
  rw [e]; exact h

theorem memD : (![0, 0, 0] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range vert) := by
  have h := comb ![1 / 2, 0, 0, 1 / 2] (by intro i; fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_four]; norm_num)
  have e : (![0, 0, 0] : Fin 3 → ℝ) = ∑ i, (![1 / 2, 0, 0, 1 / 2] : Fin 4 → ℝ) i • vert i := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_four, vert] <;> norm_num
  rw [e]; exact h

theorem forward (x : Fin 3 → ℝ) (hT : x ∈ T) (hp : x 0 + x 1 + x 2 = 0) :
    x ∈ convexHull ℝ
      ({![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]} :
        Set (Fin 3 → ℝ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hT
  have hD : 0 < 2 * x 0 + x 1 + 3 := by linarith
  have hD' : 2 * x 0 + x 1 + 3 ≠ 0 := ne_of_gt hD
  have n1 : 0 ≤ x 1 - x 0 := by linarith
  have n2 : 0 ≤ -x 0 - 2 * x 1 := by linarith
  have n3 : 0 ≤ 1 + x 0 + x 1 := by linarith
  have n4 : 0 ≤ x 0 + 1 := by linarith
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, (2 * x 0 + x 1 + 3) * c = 1 ∧ 0 ≤ c :=
    ⟨_, mul_inv_cancel₀ hD', inv_nonneg.2 hD.le⟩
  let w : Fin 4 → ℝ := ![(x 1 - x 0) * (-x 0 - 2 * x 1) * c,
    2 * (x 1 - x 0) * (1 + x 0 + x 1) * c,
    2 * (x 0 + 1) * (-x 0 - 2 * x 1) * c,
    3 * (x 0 + 1) * (1 + x 0 + x 1) * c]
  let z : Fin 4 → (Fin 3 → ℝ) :=
    ![![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]]
  have hmem : ∑ i, w i • z i ∈ convexHull ℝ
      ({![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]} :
        Set (Fin 3 → ℝ)) := by
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ (fun i _ => subset_convexHull ℝ _ ?_)
    · fin_cases i
      · exact mul_nonneg (mul_nonneg n1 n2) hc0
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) n1) n3) hc0
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) n4) n2) hc0
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) n4) n3) hc0
    · rw [Fin.sum_univ_four]
      show (x 1 - x 0) * (-x 0 - 2 * x 1) * c + 2 * (x 1 - x 0) * (1 + x 0 + x 1) * c
        + 2 * (x 0 + 1) * (-x 0 - 2 * x 1) * c + 3 * (x 0 + 1) * (1 + x 0 + x 1) * c = 1
      linear_combination hc
    · fin_cases i <;> simp [z]
  have hx : x = ∑ i, w i • z i := by
    have hx2 : x 2 = -x 0 - x 1 := by linarith
    ext k
    rw [Fin.sum_univ_four]
    fin_cases k
    · show x 0 = (x 1 - x 0) * (-x 0 - 2 * x 1) * c * (-1)
        + 2 * (x 1 - x 0) * (1 + x 0 + x 1) * c * (-1)
        + 2 * (x 0 + 1) * (-x 0 - 2 * x 1) * c * (-1 / 2)
        + 3 * (x 0 + 1) * (1 + x 0 + x 1) * c * 0
      linear_combination (-(x 0)) * hc
    · show x 1 = (x 1 - x 0) * (-x 0 - 2 * x 1) * c * 0
        + 2 * (x 1 - x 0) * (1 + x 0 + x 1) * c * (1 / 2)
        + 2 * (x 0 + 1) * (-x 0 - 2 * x 1) * c * (-1 / 2)
        + 3 * (x 0 + 1) * (1 + x 0 + x 1) * c * 0
      linear_combination (-(x 1)) * hc
    · show x 2 = (x 1 - x 0) * (-x 0 - 2 * x 1) * c * 1
        + 2 * (x 1 - x 0) * (1 + x 0 + x 1) * c * (1 / 2)
        + 2 * (x 0 + 1) * (-x 0 - 2 * x 1) * c * 1
        + 3 * (x 0 + 1) * (1 + x 0 + x 1) * c * 0
      rw [hx2]
      linear_combination (x 0 + x 1) * hc
  rw [hx]; exact hmem

end OMA.Aux378880

open OMA.Aux378880 OMA.S_mo_378880 in
theorem OMA.solution : type_of% @OMA.S_mo_378880.main := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hplane⟩
    exact forward x (hull_sub_T hx) hplane
  · apply convexHull_min
    · rintro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨memA, by simp <;> norm_num⟩
      · exact ⟨memB, by simp <;> norm_num⟩
      · exact ⟨memC, by simp <;> norm_num⟩
      · exact ⟨memD, by simp <;> norm_num⟩
    · exact (convex_convexHull ℝ _).inter plane_convex

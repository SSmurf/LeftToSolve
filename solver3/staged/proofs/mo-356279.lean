import OMAStatements.S_mo_356279
import Mathlib

namespace OMA.S_mo_356279.Proof

open OMA.S_mo_356279

theorem sqrt_sq_add_zero (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x ^ 2 + 0 ^ 2) = x := by
  rw [show x ^ 2 + (0 : ℝ) ^ 2 = x ^ 2 by ring]
  exact Real.sqrt_sq hx

theorem sqrt_zero_add_sq (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (0 ^ 2 + x ^ 2) = x := by
  rw [show (0 : ℝ) ^ 2 + x ^ 2 = x ^ 2 by ring]
  exact Real.sqrt_sq hx

theorem cut (u : ℝ) (h1 : 3 / 4 ≤ u) (h2 : u < 1) :
    0 < u * (3 * u / (4 * (3 * u - 1))) ∧ u * (3 * u / (4 * (3 * u - 1))) < 1 ∧
      HasCut (0, 0) (3, 0) (0, 4) (u * (3 * u / (4 * (3 * u - 1)))) := by
  have hd : 0 < 4 * (3 * u - 1) := by linarith
  set v : ℝ := 3 * u / (4 * (3 * u - 1)) with hv
  have hv0 : 0 < v := div_pos (by linarith) hd
  have hv1 : v < 1 := by
    rw [hv, div_lt_one hd]
    linarith
  have hu0 : 0 < u := by linarith
  have h3 : 3 * u - 1 ≠ 0 := by linarith
  have hkey : 4 * v * (3 * u - 1) = 3 * u := by
    rw [hv]
    field_simp
  refine ⟨mul_pos hu0 hv0, ?_, u, v, hu0, h2, hv0, hv1, ?_, ?_⟩
  · have := mul_lt_mul'' h2 hv1 hu0.le hv0.le
    linarith
  · simp only [area, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul, sub_zero, zero_add, mul_zero]
    rw [abs_of_pos (by positivity), abs_of_pos (by norm_num)]
    ring
  · simp only [sideLength, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul, sub_zero, zero_add, mul_zero, zero_sub]
    rw [show ((0 : ℝ)) ^ 2 = 0 ^ 2 from rfl, sqrt_sq_add_zero (u * 3) (by positivity),
      sqrt_zero_add_sq (v * 4) (by positivity), sqrt_sq_add_zero 3 (by norm_num)]
    have h5 : Real.sqrt ((-3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
      rw [show (-3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have h4 : Real.sqrt ((0 : ℝ) ^ 2 + (-4) ^ 2) = 4 := by
      rw [show (0 : ℝ) ^ 2 + (-4) ^ 2 = 4 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h5, h4]
    linarith

end OMA.S_mo_356279.Proof

open OMA.S_mo_356279 OMA.S_mo_356279.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_356279.main := by
  refine ⟨(0, 0), (3, 0), (0, 4), ?_, ?_⟩
  · simp only [area]
    norm_num
  · intro n
    have hu : ∀ k : ℕ, 3 / 4 ≤ ((k : ℝ) + 3) / ((k : ℝ) + 4) ∧
        ((k : ℝ) + 3) / ((k : ℝ) + 4) < 1 := by
      intro k
      have hi : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      constructor
      · rw [le_div_iff₀ (by linarith)]
        linarith
      · rw [div_lt_one (by linarith)]
        linarith
    have hinj : ∀ u w : ℝ, 3 / 4 ≤ u → 3 / 4 ≤ w →
        u * (3 * u / (4 * (3 * u - 1))) = w * (3 * w / (4 * (3 * w - 1))) → u = w := by
      intro u w a1 b1 hij
      have hd1 : (4 * (3 * u - 1)) ≠ 0 := by linarith
      have hd2 : (4 * (3 * w - 1)) ≠ 0 := by linarith
      rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff hd1 hd2] at hij
      have hfac : (u - w) * (3 * u * w - u - w) = 0 := by linarith
      have hpos : 0 < 3 * u * w - u - w := by nlinarith
      rcases mul_eq_zero.1 hfac with h | h
      · linarith
      · linarith
    refine ⟨fun i => ((i.val : ℝ) + 3) / ((i.val : ℝ) + 4) *
      (3 * (((i.val : ℝ) + 3) / ((i.val : ℝ) + 4)) /
        (4 * (3 * (((i.val : ℝ) + 3) / ((i.val : ℝ) + 4)) - 1))), ?_, ?_⟩
    · intro i j hij
      have huw := hinj _ _ (hu i.val).1 (hu j.val).1 hij
      have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have hj : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      rw [div_eq_div_iff (by linarith) (by linarith)] at huw
      have hij' : (i.val : ℝ) = (j.val : ℝ) := by linarith
      exact Fin.ext (by exact_mod_cast hij')
    · intro i
      exact cut _ (hu i.val).1 (hu i.val).2

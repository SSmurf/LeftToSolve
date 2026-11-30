import OMAStatements.S_mo_43552
import Mathlib

namespace OMA.Aux43552

open OMA.S_mo_43552 Polynomial

lemma quartic_eval (R r : ℝ) (p d : Vec) (t : ℝ) :
    (quartic R r p d).eval t =
      (dot (atParam p d t) (atParam p d t) + R ^ 2 - r ^ 2) ^ 2
        - 4 * R ^ 2 * ((atParam p d t).x ^ 2 + (atParam p d t).y ^ 2) := by
  simp only [quartic, dot, atParam, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

lemma quartic_ne (R r : ℝ) (p d : Vec) (hd : 0 < dot d d) : quartic R r p d ≠ 0 := by
  intro h
  have e : ∀ t : ℝ, (0 : ℝ) = (dot (atParam p d t) (atParam p d t) + R ^ 2 - r ^ 2) ^ 2
        - 4 * R ^ 2 * ((atParam p d t).x ^ 2 + (atParam p d t).y ^ 2) := by
    intro t
    rw [← quartic_eval, h, eval_zero]
  have h0 := e 0
  have h1 := e 1
  have h2 := e (-1)
  have h3 := e 2
  have h4 := e (-2)
  simp only [dot, atParam] at h0 h1 h2 h3 h4
  have h5 : 24 * (dot d d) ^ 2 = 0 := by
    simp only [dot]
    linear_combination -h3 + 4 * h1 - 6 * h0 + 4 * h2 - h4
  have h6 : (dot d d) ^ 2 = 0 := by linarith
  exact absurd h6 (pow_ne_zero 2 hd.ne')

lemma torus_iff (R r : ℝ) (hr : 0 < r) (hR : r < R) (q : Vec) :
    onTorus R r q ↔ (dot q q + R ^ 2 - r ^ 2) ^ 2 - 4 * R ^ 2 * (q.x ^ 2 + q.y ^ 2) = 0 := by
  unfold onTorus dot
  have hρ0 : 0 ≤ Real.sqrt (q.x ^ 2 + q.y ^ 2) := Real.sqrt_nonneg _
  have hρ : Real.sqrt (q.x ^ 2 + q.y ^ 2) * Real.sqrt (q.x ^ 2 + q.y ^ 2) = q.x ^ 2 + q.y ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  generalize Real.sqrt (q.x ^ 2 + q.y ^ 2) = ρ at *
  constructor
  · intro h
    linear_combination
      (q.x * q.x + q.y * q.y + q.z * q.z + R ^ 2 - r ^ 2 + 2 * R * ρ) * h
        - (q.x * q.x + q.y * q.y + q.z * q.z + R ^ 2 - r ^ 2 + 2 * R * ρ) * hρ + 4 * R ^ 2 * hρ
  · intro h
    have hfac : (q.x * q.x + q.y * q.y + q.z * q.z + R ^ 2 - r ^ 2 - 2 * R * ρ) *
        (q.x * q.x + q.y * q.y + q.z * q.z + R ^ 2 - r ^ 2 + 2 * R * ρ) = 0 := by
      linear_combination h - 4 * R ^ 2 * hρ
    have hpos : 0 < q.x * q.x + q.y * q.y + q.z * q.z + R ^ 2 - r ^ 2 + 2 * R * ρ := by
      nlinarith [mul_nonneg hρ0 hρ0, mul_self_nonneg q.z,
        mul_nonneg (by linarith : (0 : ℝ) ≤ R) hρ0, mul_self_nonneg q.x, mul_self_nonneg q.y]
    have hS : q.x * q.x + q.y * q.y + q.z * q.z + R ^ 2 - r ^ 2 - 2 * R * ρ = 0 :=
      (mul_eq_zero.1 hfac).resolve_right hpos.ne'
    linear_combination hS + hρ

lemma may_of_hit (R r : ℝ) (hr : 0 < r) (hR : r < R) (p d : Vec) (hd : 0 < dot d d) (t : ℝ)
    (h : onTorus R r (atParam p d t)) : mayHit R r p d := by
  unfold onTorus at h
  have hρ0 : 0 ≤ Real.sqrt ((atParam p d t).x ^ 2 + (atParam p d t).y ^ 2) := Real.sqrt_nonneg _
  have hρ : Real.sqrt ((atParam p d t).x ^ 2 + (atParam p d t).y ^ 2) *
      Real.sqrt ((atParam p d t).x ^ 2 + (atParam p d t).y ^ 2) =
        (atParam p d t).x ^ 2 + (atParam p d t).y ^ 2 := Real.mul_self_sqrt (by positivity)
  generalize Real.sqrt ((atParam p d t).x ^ 2 + (atParam p d t).y ^ 2) = ρ at *
  have hz : (atParam p d t).z = p.z + t * d.z := rfl
  generalize hzz : (atParam p d t).z = z at *
  have h1 : (ρ - R) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg z]
  have h2 : z ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (ρ - R)]
  have hρle : ρ ≤ R + r := by nlinarith
  have hzle : |z| ≤ r := abs_le_of_sq_le_sq h2 hr.le
  have hq : dot d d * t ^ 2 + 2 * dot p d * t + dot p p ≤ (R + r) ^ 2 := by
    have e1 : dot d d * t ^ 2 + 2 * dot p d * t + dot p p = ρ * ρ + z ^ 2 := by
      rw [hρ, hz]
      simp only [dot, atParam]
      ring
    rw [e1]
    nlinarith
  have hdisc : (dot d d * t + dot p d) ^ 2 ≤
      (dot p d) ^ 2 - dot d d * (dot p p - (R + r) ^ 2) := by
    nlinarith [mul_nonneg hd.le (by linarith :
      (0 : ℝ) ≤ (R + r) ^ 2 - (dot d d * t ^ 2 + 2 * dot p d * t + dot p p))]
  have hsq : |dot d d * t + dot p d| ≤
      Real.sqrt ((dot p d) ^ 2 - dot d d * (dot p p - (R + r) ^ 2)) := Real.abs_le_sqrt hdisc
  have hid : dot d d * p.z - dot p d * d.z = dot d d * z - (dot d d * t + dot p d) * d.z := by
    rw [hz]
    ring
  change 0 ≤ (dot p d) ^ 2 - dot d d * (dot p p - (R + r) ^ 2) ∧
    |dot d d * p.z - dot p d * d.z| ≤
      dot d d * r + |d.z| * Real.sqrt ((dot p d) ^ 2 - dot d d * (dot p p - (R + r) ^ 2))
  refine ⟨le_trans (sq_nonneg _) hdisc, ?_⟩
  rw [hid]
  calc |dot d d * z - (dot d d * t + dot p d) * d.z|
      ≤ |dot d d * z| + |(dot d d * t + dot p d) * d.z| := abs_sub _ _
    _ = dot d d * |z| + |dot d d * t + dot p d| * |d.z| := by
        rw [abs_mul, abs_mul, abs_of_pos hd]
    _ ≤ dot d d * r +
        |d.z| * Real.sqrt ((dot p d) ^ 2 - dot d d * (dot p p - (R + r) ^ 2)) := by
        nlinarith [mul_le_mul_of_nonneg_left hzle hd.le,
          mul_le_mul_of_nonneg_right hsq (abs_nonneg d.z)]

end OMA.Aux43552

open OMA.Aux43552 OMA.S_mo_43552 in
theorem OMA.solution : type_of% @OMA.S_mo_43552.main := by
  intro R r hr hR p d hd ray
  have hroot : ∀ t, t ∈ (quartic R r p d).roots ↔ onTorus R r (atParam p d t) := by
    intro t
    rw [Polynomial.mem_roots (quartic_ne R r p d hd), Polynomial.IsRoot.def, quartic_eval,
      torus_iff R r hr hR]
  unfold hits
  split_ifs with hm
  · ext t
    simp only [Set.mem_ofPred_eq]
    rw [hroot]
  · ext t
    simp only [Set.mem_empty_iff_false, false_iff, Set.mem_ofPred_eq]
    rintro ⟨h, -⟩
    exact hm (may_of_hit R r hr hR p d hd t h)

import OMAStatements.S_mo_358964
import Mathlib

namespace OMA.S_mo_358964.Proof

/-- Cauchy-Schwarz in the plane, with square roots. -/
lemma cs (p q u v : ℝ) : p * u + q * v ≤ Real.sqrt (p ^ 2 + q ^ 2) * Real.sqrt (u ^ 2 + v ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  nlinarith [sq_nonneg (p * v - q * u)]

end OMA.S_mo_358964.Proof

open OMA.S_mo_358964 OMA.S_mo_358964.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_358964.main := by
  intro xf yf a ha hf x y
  have h1sq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have h2sq : Real.sqrt ((x - xf) ^ 2 + (y - yf) ^ 2) ^ 2 = (x - xf) ^ 2 + (y - yf) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hcsq : Real.sqrt (xf ^ 2 + yf ^ 2) ^ 2 = xf ^ 2 + yf ^ 2 := Real.sq_sqrt (by positivity)
  have h1n : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_nonneg _
  have h2n : 0 ≤ Real.sqrt ((x - xf) ^ 2 + (y - yf) ^ 2) := Real.sqrt_nonneg _
  have hcn : 0 ≤ Real.sqrt (xf ^ 2 + yf ^ 2) := Real.sqrt_nonneg _
  have hc2a : Real.sqrt (xf ^ 2 + yf ^ 2) < 2 * a := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  have hcs1 := cs (-x) (-y) xf yf
  have hcs2 := cs (x - xf) (y - yf) xf yf
  rw [show (-x) ^ 2 + (-y) ^ 2 = x ^ 2 + y ^ 2 by ring] at hcs1
  generalize Real.sqrt (x ^ 2 + y ^ 2) = d1 at *
  generalize Real.sqrt ((x - xf) ^ 2 + (y - yf) ^ 2) = d2 at *
  generalize Real.sqrt (xf ^ 2 + yf ^ 2) = c at *
  have htri1 : d2 ≤ d1 + c := by
    have h : d2 ^ 2 ≤ (d1 + c) ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq' h (by linarith) |>.2
  have htri2 : d1 ≤ d2 + c := by
    have h : d1 ^ 2 ≤ (d2 + c) ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq' h (by linarith) |>.2
  have hP : P xf yf x y a =
      (4 * a * d1) ^ 2 - (d1 ^ 2 - d2 ^ 2 + 4 * a ^ 2) ^ 2 := by
    have h : P xf yf x y a = 16 * a ^ 2 * (x ^ 2 + y ^ 2) -
        ((x ^ 2 + y ^ 2) - ((x - xf) ^ 2 + (y - yf) ^ 2) + 4 * a ^ 2) ^ 2 := by
      unfold P
      ring
    rw [h, ← h1sq, ← h2sq]
    ring
  rw [hP]
  constructor
  · intro h0
    have hfac : (4 * a * d1 - (d1 ^ 2 - d2 ^ 2 + 4 * a ^ 2)) *
        (4 * a * d1 + (d1 ^ 2 - d2 ^ 2 + 4 * a ^ 2)) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with h | h
    · have hsq : d2 ^ 2 = (2 * a - d1) ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h3 | h3
      · linarith
      · linarith
    · have hsq : d2 ^ 2 = (2 * a + d1) ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h3 | h3
      · linarith
      · linarith
  · intro h
    have hd2 : d2 = 2 * a - d1 := by linarith
    rw [hd2]
    ring

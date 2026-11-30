import OMAStatements.S_mo_125564
import Mathlib

namespace OMA.S_mo_125564.Proof
open Finset

lemma alg2 (a0 b0 a1 b1 c0 d0 c1 d1 x00 x01 x10 x11 : ℝ)
    (e00 : x00 = a0 * c0 + b0 * d0) (e01 : x01 = a0 * c1 + b0 * d1)
    (e10 : x10 = a1 * c0 + b1 * d0) (e11 : x11 = a1 * c1 + b1 * d1)
    (h00 : x00 ≠ 0) (h01 : x01 ≠ 0) (h10 : x10 ≠ 0) (h11 : x11 ≠ 0) :
    1 / (2 * x00) * (1 / (2 * x11)) - 1 / (2 * x01) * (1 / (2 * x10)) =
      2 * (b1 * a0 - a1 * b0) * (2 * (d0 * c1 - c0 * d1)) /
        (2 * x00 * (2 * x01) * (2 * x10 * (2 * x11))) := by
  field_simp
  subst e00 e01 e10 e11
  ring

lemma two : CauchyTrig 2 := by
  intro μ ν h
  have hf : (univ.filter fun p : Fin 2 × Fin 2 => p.1 < p.2) = {(0, 1)} := by decide
  rw [Matrix.det_fin_two, hf, Fintype.prod_prod_type]
  simp only [Matrix.of_apply, prod_singleton, Fin.prod_univ_two]
  have key := alg2 (Real.cos (μ 0)) (Real.sin (μ 0)) (Real.cos (μ 1)) (Real.sin (μ 1))
    (Real.cos (ν 0)) (Real.sin (ν 0)) (Real.cos (ν 1)) (Real.sin (ν 1)) _ _ _ _
    (Real.cos_sub _ _) (Real.cos_sub _ _) (Real.cos_sub _ _) (Real.cos_sub _ _)
    (h 0 0) (h 0 1) (h 1 0) (h 1 1)
  rw [Real.sin_sub, Real.sin_sub]
  exact key

lemma alg3 (a0 b0 a1 b1 a2 b2 c0 d0 c1 d1 c2 d2 x00 x01 x02 x10 x11 x12 x20 x21 x22 : ℝ)
    (e00 : x00 = a0 * c0 + b0 * d0) (e01 : x01 = a0 * c1 + b0 * d1)
    (e02 : x02 = a0 * c2 + b0 * d2)
    (e10 : x10 = a1 * c0 + b1 * d0) (e11 : x11 = a1 * c1 + b1 * d1)
    (e12 : x12 = a1 * c2 + b1 * d2)
    (e20 : x20 = a2 * c0 + b2 * d0) (e21 : x21 = a2 * c1 + b2 * d1)
    (e22 : x22 = a2 * c2 + b2 * d2)
    (h00 : x00 ≠ 0) (h01 : x01 ≠ 0) (h02 : x02 ≠ 0)
    (h10 : x10 ≠ 0) (h11 : x11 ≠ 0) (h12 : x12 ≠ 0)
    (h20 : x20 ≠ 0) (h21 : x21 ≠ 0) (h22 : x22 ≠ 0) :
    1 / (2 * x00) * (1 / (2 * x11)) * (1 / (2 * x22)) -
        1 / (2 * x00) * (1 / (2 * x12)) * (1 / (2 * x21)) -
        1 / (2 * x01) * (1 / (2 * x10)) * (1 / (2 * x22)) +
        1 / (2 * x01) * (1 / (2 * x12)) * (1 / (2 * x20)) +
        1 / (2 * x02) * (1 / (2 * x10)) * (1 / (2 * x21)) -
        1 / (2 * x02) * (1 / (2 * x11)) * (1 / (2 * x20)) =
      2 * (b1 * a0 - a1 * b0) * (2 * (b2 * a0 - a2 * b0)) * (2 * (b2 * a1 - a2 * b1)) *
          (2 * (d0 * c1 - c0 * d1) * (2 * (d0 * c2 - c0 * d2)) * (2 * (d1 * c2 - c1 * d2))) /
        (2 * x00 * (2 * x01) * (2 * x02) * (2 * x10 * (2 * x11) * (2 * x12)) *
          (2 * x20 * (2 * x21) * (2 * x22))) := by
  field_simp
  subst e00 e01 e02 e10 e11 e12 e20 e21 e22
  ring

lemma three : CauchyTrig 3 := by
  intro μ ν h
  have hf : (univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2) = {(0, 1), (0, 2), (1, 2)} := by
    decide
  have hp : ∀ f : Fin 3 × Fin 3 → ℝ,
      ∏ p ∈ ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)), f p =
        f (0, 1) * f (0, 2) * f (1, 2) := by
    intro f
    rw [prod_insert (by decide), prod_insert (by decide), prod_singleton, mul_assoc]
  rw [Matrix.det_fin_three, hf, Fintype.prod_prod_type, hp, hp]
  simp only [Matrix.of_apply, Fin.prod_univ_three]
  have key := alg3 (Real.cos (μ 0)) (Real.sin (μ 0)) (Real.cos (μ 1)) (Real.sin (μ 1))
    (Real.cos (μ 2)) (Real.sin (μ 2))
    (Real.cos (ν 0)) (Real.sin (ν 0)) (Real.cos (ν 1)) (Real.sin (ν 1))
    (Real.cos (ν 2)) (Real.sin (ν 2)) _ _ _ _ _ _ _ _ _
    (Real.cos_sub _ _) (Real.cos_sub _ _) (Real.cos_sub _ _) (Real.cos_sub _ _)
    (Real.cos_sub _ _) (Real.cos_sub _ _) (Real.cos_sub _ _) (Real.cos_sub _ _)
    (Real.cos_sub _ _)
    (h 0 0) (h 0 1) (h 0 2) (h 1 0) (h 1 1) (h 1 2) (h 2 0) (h 2 1) (h 2 2)
  simp only [Real.sin_sub]
  exact key

end OMA.S_mo_125564.Proof

open OMA.S_mo_125564 OMA.S_mo_125564.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_125564.main := ⟨two, three⟩

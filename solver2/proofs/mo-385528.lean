import OMAStatements.S_mo_385528
import Mathlib

namespace OMA.Aux385528

open OMA.S_mo_385528

abbrev K := ZMod 3

/-- The indicator of the origin. -/
noncomputable def f0 : K × K → ℂ := fun w => if w = 0 then 1 else 0

lemma fourier_f0 (δ : K) (ψ : AddChar K ℂ) (z : K × K) : OMA.S_mo_385528.fourier δ ψ f0 z = 1 / 3 := by
  unfold OMA.S_mo_385528.fourier f0
  have h1 : ∑ w : K × K, (if w = 0 then (1 : ℂ) else 0) * ψ (-tr (mul δ z w)) =
      ψ (-tr (mul δ z 0)) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro w _ hw
      simp [hw]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1]
  have h2 : -tr (mul δ z 0) = 0 := by
    simp [tr, mul]
  rw [h2, AddChar.map_zero_eq_one]
  simp [ZMod.card]

lemma norm_f0 : lpNorm (4 / 3) f0 = 1 := by
  unfold lpNorm
  have h1 : ∑ w : K × K, ‖f0 w‖ ^ (4 / 3 : ℝ) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [f0]
    · intro w _ hw
      simp [f0, hw]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1, Real.one_rpow]

lemma norm_hat (δ : K) (ψ : AddChar K ℂ) :
    lpNorm 4 (OMA.S_mo_385528.fourier δ ψ f0) = (1 / 9 : ℝ) ^ (1 / 4 : ℝ) := by
  unfold lpNorm
  congr 1
  have h1 : ∀ w : K × K, ‖OMA.S_mo_385528.fourier δ ψ f0 w‖ ^ (4 : ℝ) = 1 / 81 := by
    intro w
    rw [fourier_f0]
    have : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by simp
    rw [this]
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast]
    norm_num
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
  norm_num

end OMA.Aux385528

open OMA.Aux385528 OMA.S_mo_385528 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385528.main) := by
  intro h
  have hψ : (ZMod.stdAddChar : AddChar K ℂ) ≠ 1 := by
    intro h1
    have h2 : (ZMod.stdAddChar : AddChar K ℂ) 1 = (ZMod.stdAddChar : AddChar K ℂ) 0 := by
      rw [h1]
      simp
    exact absurd (ZMod.injective_stdAddChar h2) (by decide)
  have key := h K (by rw [ZMod.ringChar_zmod_n]; norm_num) 2 (by decide) ZMod.stdAddChar hψ
    (4 / 3) 4 (by norm_num) (by norm_num) (by norm_num) f0
  rw [norm_hat, norm_f0, mul_one] at key
  have e1 : ((Fintype.card K : ℝ)) ^ ((2 : ℝ) / 4 - 2 / (4 / 3)) = 1 / 3 := by
    have : ((2 : ℝ) / 4 - 2 / (4 / 3)) = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
    simp [ZMod.card]
  rw [e1] at key
  have k2 := Real.rpow_le_rpow (by positivity) key (by norm_num : (0 : ℝ) ≤ 4)
  rw [← Real.rpow_mul (by norm_num)] at k2
  have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  have e2 : (1 / 3 : ℝ) ^ (4 : ℝ) = 1 / 81 := by
    rw [h4, Real.rpow_natCast]
    norm_num
  rw [e2] at k2
  norm_num at k2

import OMAStatements.S_mo_156515
import Mathlib

namespace OMA.S_mo_156515.Proof

open OMA.S_mo_156515

theorem least (p q : ℝ) (hp : 0 < p) (hq : 1.2 * p ≤ q) :
    IsLeast (Set.range (fun t => p * edgeCost (1 - t) + q * edgeCost t)) (1.1 * p) := by
  refine ⟨⟨0, by simp only [edgeCost]; norm_num; ring⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  simp only [edgeCost]
  have h1 : 1 - |t| ≤ |1 - t| := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (1 - t) with ⟨h', _⟩ | ⟨h', _⟩ <;>
      linarith
  have h2 : 0 ≤ |t| := abs_nonneg t
  have h3 : t ≤ |t| := le_abs_self t
  have h4 : 1 / 10 - |t| / 5 ≤ (1 - t) ^ 2 / 10 := by nlinarith [sq_nonneg t]
  have h5 : 0 ≤ t ^ 2 / 10 := by positivity
  have h6 : p * (1 - |t| + (1 / 10 - |t| / 5)) ≤ p * (|1 - t| + (1 - t) ^ 2 / 10) :=
    mul_le_mul_of_nonneg_left (by linarith) hp.le
  have h7 : q * |t| ≤ q * (|t| + t ^ 2 / 10) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h8 : 1.2 * p * |t| ≤ q * |t| := mul_le_mul_of_nonneg_right hq h2
  nlinarith

end OMA.S_mo_156515.Proof

open OMA.S_mo_156515 OMA.S_mo_156515.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156515.main) := by
  intro h
  have key := h 1 1 10 1 1 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨1.1, 1.1, 2.2, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [Prod.mk.injEq, Prod.mk.injEq] at key
    norm_num at key
  · have := least 1 (1 + 10) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  · have := least 1 (1 + 10) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  · have := least (1 + 1) 10 (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  · have := least 1 (1 + 20) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  · have := least 1 (1 + 20) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  · have := least (1 + 1) 20 (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this

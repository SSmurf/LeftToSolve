import OMAStatements.S_mo_396641
import Mathlib

namespace OMA.S_mo_396641.Proof

open OMA.S_mo_396641

/-- The product of the first coordinates, placed in the second coordinate. -/
noncomputable def g (n : ℕ) : MultilinearMap ℚ (fun _ : Fin n => ℚ × ℚ) (ℚ × ℚ) :=
  (LinearMap.inr ℚ ℚ ℚ).compMultilinearMap
    ((MultilinearMap.mkPiAlgebra ℚ (Fin n) ℚ).compLinearMap (fun _ => LinearMap.fst ℚ ℚ ℚ))

theorem g_apply (n : ℕ) (x : Fin n → ℚ × ℚ) : g n x = (0, ∏ i, (x i).1) := by
  simp [g]

noncomputable def m (n : ℕ) : MultilinearMap ℚ (fun _ : Fin n => ℚ × ℚ) (ℚ × ℚ) :=
  if n = 4 then g n else 0

theorem m_fst (n : ℕ) (x : Fin n → ℚ × ℚ) : (m n x).1 = 0 := by
  unfold m
  split_ifs <;> simp [g_apply]

theorem m_zero_of (n : ℕ) (x : Fin n → ℚ × ℚ) (i : Fin n) (hi : (x i).1 = 0) : m n x = 0 := by
  unfold m
  split_ifs
  · rw [g_apply, Finset.prod_eq_zero (Finset.mem_univ i) hi]
    rfl
  · rfl

end OMA.S_mo_396641.Proof

open OMA.S_mo_396641 OMA.S_mo_396641.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_396641.main := by
  refine ⟨ℚ, inferInstance, ℚ × ℚ, inferInstance, inferInstance, m, ?_, ?_, ?_, 4, by norm_num, ?_⟩
  · unfold m
    simp
  · intro n hn
    unfold m
    rw [if_neg]
    rintro rfl
    exact absurd hn (by decide)
  · intro n x
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
    dsimp only
    rw [m_zero_of _ _ ⟨r.val, by omega⟩, smul_zero]
    simp [insertOperation, m_fst]
  · intro h
    have := congrArg (fun F => F (fun _ => ((1:ℚ), (0:ℚ)))) h
    simp [m, g_apply] at this

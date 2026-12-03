import OMAStatements.S_mo_415262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415262.main := by
  intro 𝔸 _ _ _ A B a hAB hsum
  have hsq : (A + B)^2 = A^2 + B^2 := by
    have : (A+B)^2 = A^2 + B^2 + (A*B + B*A) := by noncomm_ring
    rw [this, hAB, add_zero]
  have he : ∀ k, (A+B)^(2*k) = (A^2+B^2)^k := fun k => by rw [pow_mul, hsq]
  have ho : ∀ k, (A+B)^(2*k+1) = (A+B) * (A^2+B^2)^k := fun k => by rw [pow_succ', he]
  have hpow : ∀ k, ‖(A+B)^k‖ ≤ max 1 ‖(1:𝔸)‖ * ‖A+B‖^k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · calc ‖(A+B)^k‖ ≤ ‖A+B‖^k := norm_pow_le' _ hk
        _ ≤ max 1 ‖(1:𝔸)‖ * ‖A+B‖^k := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have hS : Summable (fun k => a k • (A+B)^k) := by
    refine Summable.of_norm_bounded (g := fun k => max 1 ‖(1:𝔸)‖ * (‖a k‖ * ‖A+B‖^k))
      (hsum.mul_left _) ?_
    intro k
    calc ‖a k • (A+B)^k‖ ≤ ‖a k‖ * ‖(A+B)^k‖ := norm_smul_le _ _
      _ ≤ ‖a k‖ * (max 1 ‖(1:𝔸)‖ * ‖A+B‖^k) := by gcongr; exact hpow k
      _ = _ := by ring
  have hSe : Summable (fun k => a (2*k) • (A+B)^(2*k)) :=
    hS.comp_injective (i := fun k => 2*k) (fun x y h => by simpa using h)
  have hSo : Summable (fun k => a (2*k+1) • (A+B)^(2*k+1)) :=
    hS.comp_injective (i := fun k => 2*k+1) (fun x y h => by simpa using h)
  have hSo' : Summable (fun k => a (2*k+1) • (A^2+B^2)^k) := by
    by_cases h0 : A + B = 0
    · have hz : A^2 + B^2 = 0 := by rw [← hsq, h0]; simp
      refine summable_of_ne_finset_zero (s := {0}) ?_
      intro k hk
      have : k ≠ 0 := by simpa using hk
      rw [hz, zero_pow this, smul_zero]
    · have hpos : 0 < ‖A+B‖ := norm_pos_iff.2 h0
      have hsum' : Summable (fun k => ‖a (2*k+1)‖ * ‖A+B‖^(2*k+1)) :=
        hsum.comp_injective (i := fun k => 2*k+1) (fun x y h => by simpa using h)
      refine Summable.of_norm_bounded
        (g := fun k => max 1 ‖(1:𝔸)‖ * ‖A+B‖⁻¹ * (‖a (2*k+1)‖ * ‖A+B‖^(2*k+1)))
        (hsum'.mul_left _) ?_
      intro k
      calc ‖a (2*k+1) • (A^2+B^2)^k‖ ≤ ‖a (2*k+1)‖ * ‖(A+B)^(2*k)‖ := by
            rw [he]; exact norm_smul_le _ _
        _ ≤ ‖a (2*k+1)‖ * (max 1 ‖(1:𝔸)‖ * ‖A+B‖^(2*k)) := by gcongr; exact hpow (2*k)
        _ = _ := by rw [pow_succ]; field_simp
  have h := tsum_even_add_odd (f := fun k => a k • (A+B)^k) hSe hSo
  rw [← h]
  congr 1
  · exact tsum_congr (fun k => by rw [he])
  · rw [← hSo'.tsum_mul_left]
    exact tsum_congr (fun k => by rw [ho, mul_smul_comm])

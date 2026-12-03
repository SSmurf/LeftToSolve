import OMAStatements.S_mo_181604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181604.main := by
  intro V G C k hC hk
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => (⟨(c v).val / k, ?_⟩ : Fin ((C - 1) / k + 1))) ?_⟩
    · have : (c v).val ≤ C - 1 := by have := (c v).isLt; omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
    · intro u v huv h
      have hq : (c u).val / k = (c v).val / k := by simpa using congrArg Fin.val h
      have hd := hc u v huv
      have h1 := Nat.div_add_mod (c u).val k
      have h2 := Nat.div_add_mod (c v).val k
      have h3 := Nat.mod_lt (c u).val hk
      have h4 := Nat.mod_lt (c v).val hk
      rw [hq] at h1
      unfold Nat.dist at hd
      omega
  · rintro ⟨χ⟩
    refine ⟨fun v => ⟨k * (χ v).val, ?_⟩, fun u v huv => ?_⟩
    · have h1 : (χ v).val ≤ (C - 1) / k := Nat.lt_succ_iff.1 (χ v).isLt
      have h2 : k * (χ v).val ≤ k * ((C - 1) / k) := Nat.mul_le_mul_left k h1
      have h3 : k * ((C - 1) / k) ≤ C - 1 := Nat.mul_div_le _ _
      omega
    · have hne : (χ u).val ≠ (χ v).val := fun h => χ.valid huv (Fin.ext h)
      show k ≤ Nat.dist (k * (χ u).val) (k * (χ v).val)
      rw [Nat.dist_mul_left]
      exact Nat.le_mul_of_pos_right k (Nat.dist_pos_of_ne hne)

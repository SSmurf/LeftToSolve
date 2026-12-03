import OMAStatements.S_mo_137321
import Mathlib

open OMA.S_mo_137321 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_137321.main := by
  intro m n A b
  have cast_feas : ∀ x : Fin n → ℤ, feasible A b x →
      (fun i => (x i : ℝ)) ∈ realPoints A b := by
    intro x hx i
    have h1 := hx i
    have e : (A.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (x i : ℝ)) i = (((A *ᵥ x) i : ℤ) : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [e]
    exact_mod_cast h1
  refine ⟨fun B hB => ?_, fun hbd => ?_, fun B U V hnn hU hV hb => ?_⟩
  · rw [search, decide_eq_true_iff]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨_, hw⟩
    · rintro ⟨x, hx⟩
      have hbx := hB _ (cast_feas x hx)
      have hbi : ∀ i, -(B : ℤ) ≤ x i ∧ x i ≤ B := by
        intro i
        have h2 := abs_le.1 (hbx i)
        constructor
        · exact_mod_cast h2.1
        · exact_mod_cast h2.2
      let w : Fin n → Fin (2 * B + 1) := fun i => ⟨(x i + B).toNat, by have := hbi i; omega⟩
      refine ⟨w, ?_⟩
      have e : latticePoint B w = x := by
        funext i
        simp only [latticePoint, w]
        have := hbi i
        omega
      rw [e]
      exact hx
  · obtain ⟨r, hr⟩ := hbd.subset_closedBall 0
    refine ⟨⌈r⌉₊, fun x hx i => ?_⟩
    have h1 := hr hx
    rw [mem_closedBall_zero_iff] at h1
    calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := norm_le_pi_norm x i
      _ ≤ r := h1
      _ ≤ ⌈r⌉₊ := Nat.le_ceil r
  · intro x hx i
    have mono : ∀ W : Matrix (Fin n) (Fin m) ℝ, (∀ i j, 0 ≤ W i j) →
        ∀ i, (W *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x)) i ≤ (W *ᵥ fun j => (b j : ℝ)) i := by
      intro W hW i
      change ∑ j, W i j * (A.map (Int.cast : ℤ → ℝ) *ᵥ x) j ≤ ∑ j, W i j * (b j : ℝ)
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (hW i j)
    have hu := mono U (fun i j => (hnn i j).1) i
    have hv := mono V (fun i j => (hnn i j).2) i
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] at hu
    rw [Matrix.mulVec_mulVec, hV, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply] at hv
    have h1 := (hb i).1
    have h2 := (hb i).2
    exact abs_le.2 ⟨by linarith, by linarith⟩

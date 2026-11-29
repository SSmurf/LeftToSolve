import OMAStatements.S_arxiv_1909_08577

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08577.main := by
  intro R _ d D hdd h
  dsimp only
  have hddx : ∀ x : R, d * (d * x) = 0 := fun x => by rw [← mul_assoc, hdd, zero_mul]
  rcases h with hA | hB
  · -- d D d = d: then P = D d is idempotent
    have hA' : d * (D * d) = d := by rw [← mul_assoc]; exact hA
    have hAx : ∀ x : R, d * (D * (d * x)) = d * x := fun x => by
      rw [← mul_assoc D, ← mul_assoc, hA']
    refine ⟨?_, ?_, fun _ => ?_, fun _ hB => ?_⟩
    · simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hA', hAx, hdd, hddx, mul_zero,
        zero_mul, sub_zero, sub_self]
    · simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hA', hAx, hdd, hddx, mul_zero,
        zero_mul, sub_zero, sub_self]
    · simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hA', hAx, hdd, hddx, mul_zero,
        zero_mul, sub_zero, sub_self]
    · rename_i hDD
      have hB' : D * (d * D) = D := by rw [← mul_assoc]; exact hB
      have hDDx : ∀ x : R, D * (D * x) = 0 := fun x => by rw [← mul_assoc, hDD, zero_mul]
      simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hB', hDD, hDDx, mul_zero,
        zero_mul, sub_zero, sub_self]
  · -- D d D = D
    have hB' : D * (d * D) = D := by rw [← mul_assoc]; exact hB
    have hBx : ∀ x : R, D * (d * (D * x)) = D * x := fun x => by
      rw [← mul_assoc d, ← mul_assoc, hB']
    refine ⟨?_, ?_, fun hA => ?_, fun hDD _ => ?_⟩
    · simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hB', hBx, hdd, hddx, mul_zero,
        zero_mul, sub_zero, sub_self]
    · simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hB', hBx, hdd, hddx, mul_zero,
        zero_mul, sub_zero, sub_self]
    · have hA' : d * (D * d) = d := by rw [← mul_assoc]; exact hA
      have hAx : ∀ x : R, d * (D * (d * x)) = d * x := fun x => by
        rw [← mul_assoc D, ← mul_assoc, hA']
      simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hA', hAx, hdd, hddx, mul_zero,
        zero_mul, sub_zero, sub_self]
    · have hDDx : ∀ x : R, D * (D * x) = 0 := fun x => by rw [← mul_assoc, hDD, zero_mul]
      simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hB', hDD, hDDx, mul_zero,
        zero_mul, sub_zero, sub_self]

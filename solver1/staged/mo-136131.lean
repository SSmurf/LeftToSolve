import OMAStatements.S_mo_136131

open MvPolynomial OMA.S_mo_136131

theorem OMA.solution : type_of% @OMA.S_mo_136131.main := by
  intro q hq
  refine ⟨X 0 ^ 2 - X 0, X 0, ?_, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt] <;>
      simp [totalDegree_X_pow, totalDegree_neg, totalDegree_X]
  · rw [totalDegree_X]; norm_num
  · intro x v hS hd
    have key1 : differential (X 0 ^ 2 - X 0 : MvPolynomial (Fin 3) (ZMod q)) x v
        = (2 * x 0 - 1) * v 0 := by
      simp [differential, Fin.sum_univ_three, pderiv_X, Pi.single_apply]
      try ring
    have key2 : differential (X 0 : MvPolynomial (Fin 3) (ZMod q)) x v = v 0 := by
      simp [differential, Fin.sum_univ_three, pderiv_X, Pi.single_apply]
    rw [key1] at hd
    rw [key2]
    have hS' : x 0 * (x 0 - 1) = 0 := by
      simp only [map_sub, map_pow, eval_X] at hS
      linear_combination hS
    rcases mul_eq_zero.1 hS' with h | h
    · rw [h] at hd
      have : -(v 0) = 0 := by linear_combination hd
      exact neg_eq_zero.1 this
    · have h1 : x 0 = 1 := by linear_combination h
      rw [h1] at hd
      linear_combination hd
  · exact ⟨fun _ => 0, fun _ => 1, by simp, by simp, by simp⟩

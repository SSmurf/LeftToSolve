import OMAStatements.S_mo_369117

theorem OMA.solution : type_of% @OMA.S_mo_369117.main := by
  intro ε hε
  let u : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ := fun x =>
    ⟨!![1, x; 0, 1], by norm_num [Matrix.det_fin_two]⟩
  have hu : ∀ x i j, (u x : Matrix (Fin 2) (Fin 2) ℝ) i j = !![1, x; 0, 1] i j :=
    fun _ _ _ => rfl
  have hmul : ∀ x y, u (x + y) = u x * u y := by
    intro x y
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hu, add_comm]
  let φ : Multiplicative ℝ →* Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    { toFun := fun x => u (Multiplicative.toAdd x)
      map_one' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hu]
      map_mul' := fun x y => hmul (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
  have hφ : ∀ x : ℝ, φ (Multiplicative.ofAdd x) = u x := fun _ => rfl
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (Real.sqrt 2) (Nat.succ_pos N)
  have hxε : |(k : ℝ) * Real.sqrt 2 - j| < ε := by
    refine lt_of_le_of_lt hjk (lt_of_le_of_lt ?_ hN)
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have hx0 : (k : ℝ) * Real.sqrt 2 - j ≠ 0 := by
    intro h0
    have hirr : Irrational ((k : ℝ) * Real.sqrt 2) := irrational_sqrt_two.intCast_mul (by omega)
    exact hirr.ne_int j (by linarith)
  have hg : φ (Multiplicative.ofAdd (Real.sqrt 2)) ^ k * φ (Multiplicative.ofAdd 1) ^ (-j) =
      u ((k : ℝ) * Real.sqrt 2 - j) := by
    rw [← map_zpow φ, ← map_zpow φ, ← map_mul φ, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, hφ]
    congr 1
    simp only [zsmul_eq_mul, Int.cast_neg, mul_one]
    ring
  refine ⟨φ (Multiplicative.ofAdd (Real.sqrt 2)) ^ k * φ (Multiplicative.ofAdd 1) ^ (-j), ?_, ?_, ?_⟩
  · apply Subgroup.mul_mem <;> apply Subgroup.zpow_mem <;> apply Subgroup.subset_closure
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [hg]
    intro h
    apply hx0
    have h01 := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
    simpa [hu] using h01
  · rw [hg]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hu, hε]
    simpa using hxε

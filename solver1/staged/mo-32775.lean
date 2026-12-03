import OMAStatements.S_mo_32775

open Polynomial OMA.S_mo_32775

theorem OMA.solution : type_of% @OMA.S_mo_32775.main := by
  intro s
  have g0 : ∀ q n, gaussian q n 0 = 1 := by intro q n; cases n <;> simp [gaussian]
  have gbig : ∀ q n k, n < k → gaussian q n k = 0 := by
    intro q n
    induction n with
    | zero =>
      intro k hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
      simp [gaussian]
    | succ n ih =>
      intro k hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
      rw [gaussian, ih k' (by omega), ih (k' + 1) (by omega)]
      ring
  let Bq : ℂ → Module.End ℂ ℂ[X] := fun q =>
    { toFun := fun f => X * f + C s * (f.comp (C q * X) - f)
      map_add' := fun f g => by simp only [add_comp]; ring
      map_smul' := fun c f => by
        simp only [smul_eq_C_mul, mul_comp, C_comp, RingHom.id_apply]; ring }
  have hB : ∀ q f, Bq q f = X * f + C s * (f.comp (C q * X) - f) := fun q f => rfl
  refine ⟨fun n => (X + C s) ^ n, Bq, fun n => rfl, fun f => ?_, fun q n j => ?_⟩
  · rw [hB]; simp
  · show ((aeval (Bq q) ((X + C s) ^ n)) 1).coeff j = _
    rw [map_pow, map_add, aeval_X, aeval_C]
    set T := Bq q + algebraMap ℂ (Module.End ℂ ℂ[X]) s with hTdef
    have hTg : ∀ g : ℂ[X], T g = X * g + C s * g.comp (C q * X) := by
      intro g
      rw [hTdef, LinearMap.add_apply, hB, Module.algebraMap_end_apply, smul_eq_C_mul]
      ring
    induction n generalizing j with
    | zero =>
      rw [pow_zero, Module.End.one_apply]
      cases j <;> simp [coeff_one, gaussian]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, hTg]
      cases j with
      | zero =>
        simp only [coeff_add, coeff_X_mul_zero, coeff_C_mul, comp_C_mul_X_coeff, pow_zero,
          mul_one, zero_add]
        rw [ih 0, g0, g0]
        simp only [Nat.sub_zero, one_mul]
        ring
      | succ j =>
        rw [coeff_add, coeff_X_mul, coeff_C_mul, comp_C_mul_X_coeff, ih j, ih (j + 1), gaussian]
        rcases Nat.lt_or_ge n (j + 1) with h | h
        · rw [gbig q n (j + 1) h, show n + 1 - (j + 1) = n - j by omega]
          ring
        · obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - (j + 1), by omega⟩
          rw [show j + 1 + d - j = d + 1 by omega, show j + 1 + d - (j + 1) = d by omega,
            show j + 1 + d + 1 - (j + 1) = d + 1 by omega]
          ring

import OMAStatements.S_mo_275343

theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A hA
  have key : (Int.castRingHom (ZMod 2)) A.det = 0 := by
    rw [RingHom.map_det, ← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun _ => 1, fun h => ?_, ?_⟩
    · have := congr_fun h ⟨0, hn⟩
      simp at this
    · funext j
      simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply]
      rw [← map_sum]
      obtain ⟨r, hr⟩ := hA j
      rw [hr, map_add, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have h2 : ((2 : ℕ) : ℤ) ∣ A.det := (ZMod.intCast_zmod_eq_zero_iff_dvd A.det 2).mp (by simpa using key)
  push_cast at h2
  omega

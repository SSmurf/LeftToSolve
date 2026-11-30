import OMAStatements.S_mo_268443

def Aex : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of fun i j =>
  if (i.val < 8 ∧ 8 ≤ j.val ∧ (i.val / 2 ^ ((j.val - 8) / 2)) % 2 = (j.val - 8) % 2) ∨
      (j.val < 8 ∧ 8 ≤ i.val ∧ (j.val / 2 ^ ((i.val - 8) / 2)) % 2 = (i.val - 8) % 2)
  then 1 else 0

def Bex : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of fun i j =>
  if ((i.val = 0 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 6) ∧ 8 ≤ j.val) ∨
      ((j.val = 0 ∨ j.val = 3 ∨ j.val = 5 ∨ j.val = 6) ∧ 8 ≤ i.val)
  then 1 - Aex i j else Aex i j

def Pex : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of fun i j =>
  if (i.val = 0 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 6) ∧ (j.val = 0 ∨ j.val = 3 ∨ j.val = 5 ∨ j.val = 6)
  then (if i = j then -1 else 1) else (if i = j then 2 else 0)

lemma PP : Pex * Pex = (4 : ℤ) • (1 : Matrix (Fin 14) (Fin 14) ℤ) := by decide +kernel

lemma PAP : Pex * Aex * Pex = (4 : ℤ) • Bex := by decide +kernel

lemma charpoly_eq : Bex.charpoly = Aex.charpoly := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  have hPP : Pex.map (Int.castRingHom ℚ) * Pex.map (Int.castRingHom ℚ) =
      (4 : ℚ) • (1 : Matrix (Fin 14) (Fin 14) ℚ) := by
    rw [← Matrix.map_mul, PP]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hPAP : Pex.map (Int.castRingHom ℚ) * Aex.map (Int.castRingHom ℚ) * Pex.map (Int.castRingHom ℚ) =
      (4 : ℚ) • Bex.map (Int.castRingHom ℚ) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, PAP]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  set Q : Matrix (Fin 14) (Fin 14) ℚ := (1 / 2 : ℚ) • Pex.map (Int.castRingHom ℚ) with hQ
  have hQQ : Q * Q = 1 := by
    rw [hQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPP, smul_smul]
    norm_num
  have hB : Bex.map (Int.castRingHom ℚ) = Q * Aex.map (Int.castRingHom ℚ) * Q := by
    rw [hQ, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPAP, smul_smul]
    norm_num
  rw [hB, Matrix.charpoly_mul_comm, ← mul_assoc, hQQ, one_mul]

lemma B01 : ∀ i j : Fin 14, Bex i j = 0 ∨ Bex i j = 1 := by
  intro i j
  unfold Bex Aex
  simp only [Matrix.of_apply]
  split_ifs <;> simp

lemma Bdiag : ∀ i : Fin 14, Bex i i = 0 := by decide +kernel

lemma degA : ∀ i j : Fin 14, i ≠ j → ∑ k, Aex i k = 3 → ∑ k, Aex j k = 3 →
    ∑ k, Aex i k * Aex j k ≤ 2 := by decide +kernel

lemma degB0 : ∑ k, Bex 0 k = 3 := by decide +kernel

lemma degB7 : ∑ k, Bex 7 k = 3 := by decide +kernel

lemma cnB : ∑ k, Bex 0 k * Bex 7 k = 3 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_268443.main := by
  intro A
  refine ⟨Bex, ?_, ?_, ?_, ?_, ?_⟩
  · show Bex.transpose = Bex
    decide +kernel
  · exact B01
  · exact Bdiag
  · exact charpoly_eq
  · rintro ⟨σ, hσ⟩
    have hdeg : ∀ i, ∑ k, Bex (σ i) k = ∑ k, Aex i k := fun i => by
      rw [← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun k _ => hσ i k
    have hcn : ∀ i j, ∑ k, Bex (σ i) k * Bex (σ j) k = ∑ k, Aex i k * Aex j k := fun i j => by
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hσ i k, hσ j k]
      rfl
    have h0 := hdeg (σ.symm 0)
    have h7 := hdeg (σ.symm 7)
    have hc := hcn (σ.symm 0) (σ.symm 7)
    simp only [Equiv.apply_symm_apply] at h0 h7 hc
    rw [degB0] at h0
    rw [degB7] at h7
    rw [cnB] at hc
    have hne : σ.symm 0 ≠ σ.symm 7 := fun h => absurd (σ.symm.injective h) (by decide)
    have := degA _ _ hne h0.symm h7.symm
    omega

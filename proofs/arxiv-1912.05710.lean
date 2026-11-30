import OMAStatements.S_arxiv_1912_05710
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05710.main := by
  intro n A B d hd hA hB
  have hA' : Matrix.diagonal d * A.transpose = A * Matrix.diagonal d := by
    have := hA
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.diagonal_transpose] at this
    exact this
  have hB' : Matrix.diagonal d * B.transpose = B * Matrix.diagonal d := by
    have := hB
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.diagonal_transpose] at this
    exact this
  have hDinv : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd i).ne'
  have expand : ∀ (c : ℚ) (P Q : Matrix (Fin n) (Fin n) ℚ),
      Matrix.diagonal d * Q.transpose = Q * Matrix.diagonal d →
      (c • 1 + P) * Matrix.diagonal d * (c • 1 + Q.transpose)
        = c • (c • Matrix.diagonal d) + c • (Q * Matrix.diagonal d)
          + c • (P * Matrix.diagonal d) + P * (Q * Matrix.diagonal d) := by
    intro c P Q hQ
    rw [← hQ]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, smul_add]
    abel
  have norm_eq : ∀ (P : Matrix (Fin n) (Fin n) ℚ) (z : ℚ),
      OMA.S_arxiv_1912_05710.normalized P z = (z + z⁻¹ - 2) • 1 + P := by
    intro P z
    simp only [OMA.S_arxiv_1912_05710.normalized, OMA.S_arxiv_1912_05710.interior, sub_smul]
    abel
  have key : ∀ z : ℚ,
      OMA.S_arxiv_1912_05710.normalized A z * Matrix.diagonal d *
          (OMA.S_arxiv_1912_05710.normalized B z).transpose
        - OMA.S_arxiv_1912_05710.normalized B z * Matrix.diagonal d *
          (OMA.S_arxiv_1912_05710.normalized A z).transpose
        = (A * B - B * A) * Matrix.diagonal d := by
    intro z
    rw [norm_eq, norm_eq]
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
    rw [expand _ A B hB', expand _ B A hA']
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
    abel
  constructor
  · rintro ⟨h, h2⟩
    refine ⟨?_, h2⟩
    have h1 := key 1
    rw [h 1 one_ne_zero, sub_self] at h1
    have h3 : A * B - B * A = 0 := by
      calc A * B - B * A
          = (A * B - B * A) * (Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹)) := by
            rw [hDinv, Matrix.mul_one]
        _ = ((A * B - B * A) * Matrix.diagonal d) * Matrix.diagonal (fun i => (d i)⁻¹) := by
            rw [Matrix.mul_assoc]
        _ = 0 := by rw [← h1, Matrix.zero_mul]
    exact sub_eq_zero.mp h3
  · rintro ⟨h, h2⟩
    refine ⟨fun z _ => ?_, h2⟩
    have h1 := key z
    rw [h, sub_self, Matrix.zero_mul] at h1
    exact sub_eq_zero.mp h1

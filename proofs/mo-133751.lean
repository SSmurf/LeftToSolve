import OMAStatements.S_mo_133751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133751.main := by
  intro m n hnm A B _
  let S : Set (Matrix (Fin m) (Fin n) ℝ) := {X | X.transpose * X = 1}
  let F : Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun X => (X.transpose * A * X).trace + (X.transpose * B).trace
  have hF : Continuous F :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).matrix_trace.add
      (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_trace
  have hSc : IsClosed S :=
    isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  have hSb : (S : Set (Fin m → Fin n → ℝ)) ⊆
      Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (-1:ℝ) 1)) := by
    intro X hX i _ j _
    have h1 := congrFun (congrFun hX j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
    have h2 : X i j * X i j ≤ 1 := by
      rw [← h1]
      exact Finset.single_le_sum (f := fun k => X k j * X k j)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
    constructor <;> nlinarith
  have hcomp : IsCompact S :=
    (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))).of_isClosed_subset
      hSc hSb
  have hne : S.Nonempty := ⟨(1 : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hnm.le), by
    show ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hnm.le)).transpose *
      (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hnm.le) = 1
    rw [Matrix.transpose_submatrix, Matrix.transpose_one,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
      Matrix.submatrix_one _ (Fin.castLE_injective _)]⟩
  obtain ⟨X, hX, hmin⟩ := hcomp.exists_isMinOn hne hF.continuousOn
  exact ⟨X, hX, fun Y hY => isMinOn_iff.1 hmin Y hY⟩

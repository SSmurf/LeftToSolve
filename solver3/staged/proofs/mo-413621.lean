import OMAStatements.S_mo_413621
import Mathlib

namespace OMA.S_mo_413621.Proof

open Filter Matrix Topology OMA.S_mo_413621

def Af (r : ℝ) : M := !![0, (r : ℂ), 0; 0, (r : ℂ) ^ 2, (r : ℂ); 0, 0, Complex.I * (r : ℂ) ^ 2]

def Bf (r : ℝ) : M :=
  !![0, (r : ℂ), 1 + Complex.I; 0, (r : ℂ) ^ 2, Complex.I * (r : ℂ);
    0, 0, -Complex.I * (r : ℂ) ^ 2]

def Pf (r : ℝ) : M :=
  !![1, (r : ℂ), -Complex.I * (r : ℂ) ^ 2; 0, (r : ℂ) ^ 2, (r : ℂ) ^ 3;
    0, 0, -(1 - Complex.I) * (r : ℂ) ^ 4]

def df (r : ℝ) : Fin 3 → ℂ := ![0, (r : ℂ) ^ 2, Complex.I * (r : ℂ) ^ 2]

theorem conjImage (r : ℝ) (hr : r ≠ 0) : ConjImage (Af r) (Bf r) := by
  refine ⟨Pf r, df r, ?_, ?_, ?_⟩
  · have hdet : (Pf r).det = -(1 - Complex.I) * (r : ℂ) ^ 6 := by
      simp [Pf, Matrix.det_fin_three]
      ring
    rw [hdet]
    have h1 : (1 - Complex.I) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have h2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    exact mul_ne_zero (neg_ne_zero.2 h1) (pow_ne_zero _ h2)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Af, Pf, df, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply] <;>
      apply Complex.ext <;> simp [pow_succ] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Bf, Pf, df, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply] <;>
      apply Complex.ext <;> simp [pow_succ] <;> ring

theorem conjImage_zero : ConjImage (0 : M) 0 := by
  refine ⟨1, 0, by simp, ?_, ?_⟩
  · simp
  · ext i j
    simp

theorem contA : Continuous Af := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Af] <;> fun_prop

theorem contB : Continuous Bf := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Bf] <;> fun_prop

theorem Af_zero : Af 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Af]

noncomputable def rr (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem rr_ne (n : ℕ) : rr n ≠ 0 := by
  unfold rr
  positivity

theorem rr_tendsto : Tendsto rr atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

noncomputable def A : Bool → ℕ → M
  | true, n => Af (rr n)
  | false, _ => 0

noncomputable def B : Bool → ℕ → M
  | true, n => Bf (rr n)
  | false, _ => 0

noncomputable def L : Bool → M
  | true => Bf 0
  | false => 0

end OMA.S_mo_413621.Proof

open Filter Topology OMA.S_mo_413621 OMA.S_mo_413621.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_413621.main := by
  refine ⟨A, B, L, ?_, ?_⟩
  · intro h
    have h2 : (0 : M) 0 2 = (Bf 0) 0 2 := congrFun (congrFun h 0) 2
    have h3 := congrArg Complex.re h2
    simp [Bf] at h3
  · intro b
    cases b
    · refine ⟨fun n => conjImage_zero, ?_, ?_⟩
      · have : A false = fun _ => 0 := funext fun _ => rfl
        rw [this]
        exact tendsto_const_nhds
      · have : B false = fun _ => 0 := funext fun _ => rfl
        rw [this]
        exact tendsto_const_nhds
    · refine ⟨fun n => conjImage (rr n) (rr_ne n), ?_, ?_⟩
      · have h := (contA.tendsto 0).comp rr_tendsto
        rw [Af_zero] at h
        exact h
      · exact (contB.tendsto 0).comp rr_tendsto

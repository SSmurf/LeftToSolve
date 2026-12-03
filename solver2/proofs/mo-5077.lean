import OMAStatements.S_mo_5077
import Mathlib

namespace OMA.Aux5077

open Matrix

noncomputable def ang (q : Multiplicative ℚ) : ℂ :=
  (((Multiplicative.toAdd q : ℚ) : ℝ) : ℂ) * Complex.I

theorem ang_one : ang 1 = 0 := by simp [ang]

theorem ang_mul (a b : Multiplicative ℚ) : ang (a * b) = ang a + ang b := by
  simp [ang, add_mul]

theorem ang_cont : Continuous ang := by
  unfold ang
  exact (Complex.continuous_ofReal.comp (Rat.continuous_coe_real.comp continuous_toAdd)).mul
    continuous_const

noncomputable def rho : Multiplicative ℚ →* GL (Fin 1) ℂ where
  toFun q := ⟨diagonal (fun _ => Complex.exp (ang q)), diagonal (fun _ => Complex.exp (-ang q)),
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; rw [← Complex.exp_add]; simp,
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; rw [← Complex.exp_add]; simp⟩
  map_one' := by
    apply Units.ext
    show diagonal (fun _ => Complex.exp (ang 1)) = 1
    rw [ang_one, Complex.exp_zero, ← diagonal_one]
  map_mul' a b := by
    apply Units.ext
    show diagonal (fun _ => Complex.exp (ang (a * b)))
      = diagonal (fun _ => Complex.exp (ang a)) * diagonal (fun _ => Complex.exp (ang b))
    rw [diagonal_mul_diagonal, ang_mul]
    congr 1; funext i; rw [Complex.exp_add]

theorem rho_cont : Continuous rho := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous (fun q : Multiplicative ℚ =>
      (diagonal (fun _ => Complex.exp (ang q)) : Matrix (Fin 1) (Fin 1) ℂ))
    exact Continuous.matrix_diagonal
      (continuous_pi fun _ => Complex.continuous_exp.comp ang_cont)
  · show Continuous (fun q : Multiplicative ℚ =>
      (diagonal (fun _ => Complex.exp (-ang q)) : Matrix (Fin 1) (Fin 1) ℂ))
    exact Continuous.matrix_diagonal
      (continuous_pi fun _ => Complex.continuous_exp.comp ang_cont.neg)

theorem rho_entry (q : Multiplicative ℚ) :
    (rho q : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = Complex.exp (ang q) := by
  show (diagonal (fun _ => Complex.exp (ang q)) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = _
  simp

end OMA.Aux5077

open OMA.Aux5077 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_5077.main) := by
  intro h
  have hTD : TotallyDisconnectedSpace (Multiplicative ℚ) :=
    inferInstanceAs (TotallyDisconnectedSpace ℚ)
  have hopen := h (Multiplicative ℚ) 1 rho rho_cont {1}
  have hS : IsOpen {r : ℚ | rho (Multiplicative.ofAdd r) = 1} := hopen.preimage continuous_ofAdd
  rw [Metric.isOpen_iff] at hS
  obtain ⟨ε, hε, hball⟩ := hS 0 (by
    show rho (Multiplicative.ofAdd 0) = 1
    rw [ofAdd_zero, map_one])
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show (0 : ℝ) < min ε 1 from lt_min hε one_pos)
  have hrS : rho (Multiplicative.ofAdd r) = 1 := hball (by
    rw [Metric.mem_ball, Rat.dist_eq]
    simp only [Rat.cast_zero, sub_zero]
    rw [abs_of_pos hr0]
    exact lt_of_lt_of_le hr1 (min_le_left _ _))
  have he : Complex.exp (((r : ℝ) : ℂ) * Complex.I) = 1 := by
    have h1 := rho_entry (Multiplicative.ofAdd r)
    rw [hrS] at h1
    simp [ang] at h1
    exact h1.symm
  rw [Complex.exp_eq_one_iff] at he
  obtain ⟨n, hn⟩ := he
  have hreal : (r : ℝ) = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hpi := Real.pi_gt_three
  have hr1' : (r : ℝ) < 1 := lt_of_lt_of_le hr1 (min_le_right _ _)
  rcases le_or_gt n 0 with hn0 | hn0
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
    nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith

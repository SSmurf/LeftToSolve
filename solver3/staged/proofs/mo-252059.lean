import OMAStatements.S_mo_252059
import Mathlib

namespace OMA.S_mo_252059.Proof

open Real

theorem alg_of_pow_eq_one {z : ℂ} {m : ℕ} (hm : 0 < m) (h : z ^ m = 1) : IsAlgebraic ℚ z := by
  have h1 : IsIntegral ℚ (z ^ m) := by
    rw [h]
    exact isIntegral_one
  exact (IsIntegral.of_pow hm h1).isAlgebraic

theorem exp_pow_eq_one (q : ℚ) :
    (Complex.exp (((q * π : ℝ) : ℂ) * Complex.I)) ^ (2 * q.den) = 1 := by
  rw [← Complex.exp_nat_mul]
  have hq : (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by exact_mod_cast Rat.mul_den_eq_num q
  have h : ((2 * q.den : ℕ) : ℂ) * (((q * π : ℝ) : ℂ) * Complex.I) =
      (q.num : ℂ) * (2 * π * Complex.I) := by
    push_cast
    linear_combination (2 * π * Complex.I) * hq
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem alg_exp (q : ℚ) : IsAlgebraic ℚ (Complex.exp (((q * π : ℝ) : ℂ) * Complex.I)) :=
  alg_of_pow_eq_one (by have := q.den_pos; omega) (exp_pow_eq_one q)

theorem pow_form (n : ℕ) (hn : 0 < n) : ∃ a b : ℤ,
    ((3:ℂ) + 4 * Complex.I) ^ n = ((3 + 5 * a : ℤ) : ℂ) + ((4 + 5 * b : ℤ) : ℂ) * Complex.I := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, 0, by simp⟩
    · obtain ⟨a, b, h⟩ := ih hpos
      refine ⟨-2 + 3 * a - 4 * b, 4 + 4 * a + 3 * b, ?_⟩
      rw [pow_succ, h]
      push_cast
      linear_combination (4 * (4 + 5 * (b:ℂ))) * Complex.I_sq

theorem z_pow_ne_one (n : ℕ) (hn : 0 < n) : (((3:ℂ) + 4 * Complex.I) / 5) ^ n ≠ 1 := by
  intro h
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero n (by norm_num))] at h
  obtain ⟨a, b, hab⟩ := pow_form n hn
  rw [hab] at h
  have him := congrArg Complex.im h
  have h5 : ((5:ℂ) ^ n).im = 0 := by
    have h6 : (5:ℂ) ^ n = ((5 ^ n : ℕ) : ℂ) := by push_cast; rfl
    rw [h6, Complex.natCast_im]
  rw [h5] at him
  simp at him
  have h0 : (4 + 5 * b : ℤ) = 0 := Int.cast_injective (α := ℝ) (by push_cast; exact him)
  omega

theorem z_norm : ‖((3:ℂ) + 4 * Complex.I) / 5‖ = 1 := by
  have h : ‖((3:ℂ) + 4 * Complex.I) / 5‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  nlinarith [norm_nonneg (((3:ℂ) + 4 * Complex.I) / 5)]

theorem z_exp : Complex.exp ((Complex.arg (((3:ℂ) + 4 * Complex.I) / 5) : ℂ) * Complex.I) =
    ((3:ℂ) + 4 * Complex.I) / 5 := by
  have h := Complex.norm_mul_exp_arg_mul_I (((3:ℂ) + 4 * Complex.I) / 5)
  rw [z_norm] at h
  simpa using h

theorem z_alg : IsAlgebraic ℚ (((3:ℂ) + 4 * Complex.I) / 5) := by
  have hI : IsAlgebraic ℚ Complex.I := alg_of_pow_eq_one (by norm_num) Complex.I_pow_four
  have h : ((3:ℂ) + 4 * Complex.I) / 5 = ((3 / 5 : ℚ) : ℂ) + ((4 / 5 : ℚ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact (isAlgebraic_ratCast ℚ _).add ((isAlgebraic_ratCast ℚ _).mul hI)

theorem X_countable : {r : ℝ | ∃ θ φ : ℝ, IsAlgebraic ℚ (Complex.exp (θ * Complex.I)) ∧
    IsAlgebraic ℚ (Complex.exp (φ * Complex.I)) ∧ θ ∈ Set.Ioc (-π) π ∧
    φ ∈ Set.Ioc (-π) π ∧ φ ≠ 0 ∧ r = θ / φ}.Countable := by
  have hA : {z : ℂ | IsAlgebraic ℚ z}.Countable := Algebraic.countable ℚ ℂ
  refine (hA.image2 hA (fun z w => Complex.arg z / Complex.arg w)).mono ?_
  rintro r ⟨θ, φ, h1, h2, hθ, hφ, -, rfl⟩
  refine ⟨_, h1, _, h2, ?_⟩
  simp only
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hθ,
    Complex.arg_cos_add_sin_mul_I hφ]

end OMA.S_mo_252059.Proof

open Real OMA.S_mo_252059.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_252059.main := by
  intro X hX
  subst hX
  constructor
  · rw [Set.ssubset_iff_of_subset]
    · refine ⟨Complex.arg (((3:ℂ) + 4 * Complex.I) / 5) / π,
        ⟨Complex.arg (((3:ℂ) + 4 * Complex.I) / 5), π, ?_, ?_, Complex.arg_mem_Ioc _,
          ⟨by linarith [pi_pos], le_rfl⟩, pi_ne_zero, rfl⟩, ?_⟩
      · rw [z_exp]
        exact z_alg
      · have h := alg_exp 1
        simpa using h
      · rintro ⟨q, hq⟩
        have harg : Complex.arg (((3:ℂ) + 4 * Complex.I) / 5) = q * π := by
          rw [hq]
          field_simp
        have h1 := exp_pow_eq_one q
        rw [← harg, z_exp] at h1
        exact z_pow_ne_one _ (by have := q.den_pos; omega) h1
    · rintro _ ⟨q, rfl⟩
      set N : ℕ := ⌈|(q:ℝ)|⌉₊ + 1 with hN
      have hNpos : (0:ℝ) < N := by positivity
      have hlt : |(q:ℝ)| < N := by
        have h1 := Nat.le_ceil |(q:ℝ)|
        rw [hN]
        push_cast
        linarith
      have hs : |(q:ℝ) / N| < 1 := by
        rw [abs_div, abs_of_pos hNpos, div_lt_one hNpos]
        exact hlt
      rw [abs_lt] at hs
      refine ⟨(q / N : ℚ) * π, (1 / N : ℚ) * π, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := alg_exp (q / N)
        simpa using h
      · have h := alg_exp (1 / N)
        simpa using h
      · push_cast
        constructor <;> nlinarith [pi_pos, hs.1, hs.2]
      · push_cast
        have h1 : (1:ℝ) / N ≤ 1 := by
          rw [div_le_one hNpos]
          rw [hN]
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) ⌈|(q:ℝ)|⌉₊]
        have h2 : (0:ℝ) < 1 / N := by positivity
        constructor <;> nlinarith [pi_pos]
      · have : (0:ℝ) < ((1 / N : ℚ) : ℝ) * π := by
          push_cast
          positivity
        exact this.ne'
      · push_cast
        field_simp
  · rw [Set.ssubset_univ_iff]
    intro h
    exact Cardinal.not_countable_real (h ▸ X_countable)

import OMAStatements.S_mo_448538
import Mathlib

namespace OMA.S_mo_448538.Proof
open OMA.S_mo_448538 Polynomial Finset

noncomputable def q (d : ℝ) : Polynomial ℝ := C (1 / d) * (X ^ 3 - X ^ 2 + C d * X)

theorem q_eval (d x : ℝ) : (q d).eval x = (x ^ 3 - x ^ 2 + d * x) / d := by
  simp [q]
  ring

theorem q_deg (d : ℝ) (hd : 0 < d) : (q d).natDegree = 3 := by
  have h1 : (X ^ 3 - X ^ 2 + C d * X : Polynomial ℝ).natDegree = 3 := by
    compute_degree!
  rw [q, natDegree_C_mul (by positivity), h1]

theorem bern_half_nonneg (n k : ℕ) : 0 ≤ (bernsteinPolynomial ℝ n k).eval (1 / 2 : ℝ) := by
  simp only [bernsteinPolynomial, eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_natCast]
  positivity

theorem bern_half_self (n : ℕ) : (bernsteinPolynomial ℝ n n).eval (1 / 2 : ℝ) = (1 / 2) ^ n := by
  simp [bernsteinPolynomial]

theorem notB (p : Polynomial ℝ) (N n : ℕ) (hn : n ≤ N) (h1 : p.eval 1 = 1)
    (h2 : p.eval (1 / 2 : ℝ) < (1 / 2) ^ N) : ¬ boundedBernstein p n := by
  rintro ⟨b, hb, hp⟩
  have e1 : b n = 1 := by
    have := congrArg (eval 1) hp
    rw [h1, eval_finsetSum] at this
    simp only [eval_mul, eval_C, bernsteinPolynomial.eval_at_1, mul_ite, mul_one, mul_zero] at this
    rw [Finset.sum_ite_eq' ] at this
    simpa using this.symm
  have e2 : p.eval (1 / 2 : ℝ) = ∑ k ∈ range (n + 1), b k * (bernsteinPolynomial ℝ n k).eval (1 / 2 : ℝ) := by
    conv_lhs => rw [hp]
    rw [eval_finsetSum]
    simp only [eval_mul, eval_C]
  have e3 : b n * (bernsteinPolynomial ℝ n n).eval (1 / 2 : ℝ) ≤
      ∑ k ∈ range (n + 1), b k * (bernsteinPolynomial ℝ n k).eval (1 / 2 : ℝ) :=
    Finset.single_le_sum (f := fun k => b k * (bernsteinPolynomial ℝ n k).eval (1 / 2 : ℝ))
      (fun k hk => mul_nonneg (hb k (by simpa [Nat.lt_succ_iff] using hk)).1 (bern_half_nonneg n k))
      (by simp)
  rw [e1, one_mul, bern_half_self, ← e2] at e3
  have e4 : ((1 : ℝ) / 2) ^ N ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  linarith

end OMA.S_mo_448538.Proof

open OMA.S_mo_448538 OMA.S_mo_448538.Proof Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_448538.main := by
  intro N
  have hε : (0 : ℝ) < (1 / 2) ^ N := by positivity
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 1 / 4 + (1 / 2) ^ N / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have hd4 : 1 / 4 < d := by rw [hd]; linarith
  refine ⟨q d, q_deg d hd0, ?_, ?_, ?_, ?_⟩
  · rw [q_eval]; simp
  · rw [q_eval]; field_simp; ring
  · rintro x ⟨hx0, hx1⟩
    rw [q_eval]
    constructor
    · apply div_pos _ hd0
      nlinarith [sq_nonneg (x - 1 / 2), mul_pos hx0 (sub_pos.2 hd4)]
    · rw [div_lt_one hd0]
      nlinarith [sq_nonneg (x - 1 / 2), mul_pos hx0 (sub_pos.2 hx1), mul_pos (mul_pos hx0 (sub_pos.2 hx1)) hx0]
  · intro n hn
    refine notB _ N n hn ?_ ?_
    · rw [q_eval]; field_simp; ring
    · rw [q_eval, div_lt_iff₀ hd0]
      have : (1 / 2 : ℝ) ^ N * d > (1 / 2) ^ N * (1 / 4) := by
        apply mul_lt_mul_of_pos_left hd4 hε
      rw [hd] at this ⊢
      nlinarith

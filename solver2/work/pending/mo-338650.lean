import OMAStatements.S_mo_338650
import Mathlib

namespace OMA.Aux338650

open OMA.S_mo_338650

lemma eval_pos (e : Expr) : 1 ≤ e.eval := by
  induction e with
  | one => simp [Expr.eval]
  | add a b iha ihb =>
    simp only [Expr.eval]
    omega
  | mul a b iha ihb =>
    simp only [Expr.eval]
    exact Nat.mul_pos iha ihb

lemma ones_pos (e : Expr) : 1 ≤ e.ones := by
  induction e with
  | one => simp [Expr.ones]
  | add a b iha ihb =>
    simp only [Expr.ones]
    omega
  | mul a b iha ihb =>
    simp only [Expr.ones]
    omega

lemma pow3_ge (n : ℕ) (hn : 1 ≤ n) : 3 ≤ 3 ^ n := by
  calc 3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn

lemma pow3_jump (n : ℕ) (hn : 1 ≤ n) (h : 8 ≤ 3 ^ n) : 9 ≤ 3 ^ n := by
  have h2 : 2 ≤ n := by
    by_contra hlt
    have : n = 1 := by omega
    rw [this] at h
    norm_num at h
  calc 9 = 3 ^ 2 := by norm_num
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) h2

lemma one_add (B P Q : ℕ) (hB : 1 ≤ B) (hQ : B ^ 3 ≤ Q) (hP3 : 3 ≤ P) (hQ3 : 3 ≤ Q)
    (hQ' : 8 ≤ Q → 9 ≤ Q) : (1 + B) ^ 3 ≤ P * Q := by
  rcases Nat.lt_or_ge B 3 with hlt | hge
  · interval_cases B
    · calc (1 + 1) ^ 3 ≤ 3 * 3 := by norm_num
        _ ≤ P * Q := Nat.mul_le_mul hP3 hQ3
    · have h9 := hQ' (by simpa using hQ)
      calc (1 + 2) ^ 3 = 3 * 9 := by norm_num
        _ ≤ P * Q := Nat.mul_le_mul hP3 h9
  · have h1 : (1 + B) ^ 3 ≤ 3 * B ^ 3 := by
      have e : (1 + B) ^ 3 = B ^ 3 + 3 * B ^ 2 + 3 * B + 1 := by ring
      have e2 : B ^ 3 = B * B ^ 2 := by ring
      have h2 : 3 * B ^ 2 ≤ B * B ^ 2 := Nat.mul_le_mul_right _ hge
      have h3 : 9 ≤ B ^ 2 := by nlinarith
      have h4 : 3 * B + 1 ≤ B * B ^ 2 := by nlinarith
      rw [e, e2]
      omega
    calc (1 + B) ^ 3 ≤ 3 * B ^ 3 := h1
      _ ≤ P * Q := Nat.mul_le_mul hP3 hQ

lemma cube_le (e : Expr) : e.eval ^ 3 ≤ 3 ^ e.ones := by
  induction e with
  | one => simp [Expr.eval, Expr.ones]
  | mul a b iha ihb =>
    simp only [Expr.eval, Expr.ones]
    rw [mul_pow, pow_add]
    exact Nat.mul_le_mul iha ihb
  | add a b iha ihb =>
    simp only [Expr.eval, Expr.ones]
    have ha := eval_pos a
    have hb := eval_pos b
    have ma := ones_pos a
    have mb := ones_pos b
    rw [pow_add]
    rcases Nat.lt_or_ge a.eval 2 with h1 | h1
    · have : a.eval = 1 := by omega
      rw [this]
      exact one_add _ _ _ hb ihb (pow3_ge _ ma) (pow3_ge _ mb) (pow3_jump _ mb)
    · rcases Nat.lt_or_ge b.eval 2 with h2 | h2
      · have : b.eval = 1 := by omega
        rw [this, add_comm, mul_comm]
        exact one_add _ _ _ ha iha (pow3_ge _ mb) (pow3_ge _ ma) (pow3_jump _ ma)
      · have hab : a.eval + b.eval ≤ a.eval * b.eval := by nlinarith
        calc (a.eval + b.eval) ^ 3 ≤ (a.eval * b.eval) ^ 3 := Nat.pow_le_pow_left hab 3
          _ = a.eval ^ 3 * b.eval ^ 3 := mul_pow _ _ _
          _ ≤ 3 ^ a.ones * 3 ^ b.ones := Nat.mul_le_mul iha ihb

lemma build : ∀ n : ℕ, 2 ≤ n → ∃ e : Expr, e.eval = n ∧ 2 ^ e.ones ≤ n ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h4 : n < 4
    · interval_cases n
      · exact ⟨.add .one .one, rfl, by simp [Expr.ones]⟩
      · exact ⟨.add .one (.add .one .one), rfl, by simp [Expr.ones]⟩
    · obtain ⟨e, he, ho⟩ := ih (n / 2) (by omega) (by omega)
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk : 2 * k / 2 = k := by omega
        rw [hk] at he ho
        refine ⟨.mul (.add .one .one) e, by simp [Expr.eval, he], ?_⟩
        simp only [Expr.ones]
        have e1 : 2 ^ (1 + 1 + e.ones) = 4 * 2 ^ e.ones := by ring
        have e2 : (2 * k) ^ 3 = 8 * k ^ 3 := by ring
        rw [e1, e2]
        omega
      · have hk : (2 * k + 1) / 2 = k := by omega
        rw [hk] at he ho
        refine ⟨.add .one (.mul (.add .one .one) e), by simp [Expr.eval, he]; omega, ?_⟩
        simp only [Expr.ones]
        have e1 : 2 ^ (1 + (1 + 1 + e.ones)) = 8 * 2 ^ e.ones := by ring
        have e2 : (2 * k) ^ 3 = 8 * k ^ 3 := by ring
        have e3 : (2 * k) ^ 3 ≤ (2 * k + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        rw [e1]
        omega

end OMA.Aux338650

open OMA.Aux338650 OMA.S_mo_338650 in
theorem OMA.solution : type_of% @OMA.S_mo_338650.main := by
  constructor
  · intro e
    have h := cube_le e
    have hpos : (0 : ℝ) < (e.eval : ℝ) ^ 3 := by
      have := eval_pos e
      positivity
    have hle : ((e.eval : ℝ)) ^ 3 ≤ (3 : ℝ) ^ e.ones := by exact_mod_cast h
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) hpos hle
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h2
    simpa using h2
  · intro n hn
    obtain ⟨e, he, ho⟩ := build n hn
    refine ⟨e, he, ?_⟩
    have hle : (2 : ℝ) ^ e.ones ≤ (n : ℝ) ^ 3 := by exact_mod_cast ho
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h2
    simpa using h2

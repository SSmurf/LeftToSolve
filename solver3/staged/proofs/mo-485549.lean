import OMAStatements.S_mo_485549
import Mathlib

namespace OMA.S_mo_485549.Proof
open OMA.S_mo_485549

def K : ℕ → ℕ
  | 0 => 0
  | M + 1 => 10 * K M + dig M

noncomputable def r (M : ℕ) : ℝ := ∑' i : ℕ, (dig (M + i) : ℝ) / 10 ^ (i + 1)

theorem dig_cases (j : ℕ) : dig j = 0 ∨ dig j = 7 := by
  unfold dig
  split_ifs <;> simp

theorem dig_le (j : ℕ) : (dig j : ℝ) ≤ 7 := by
  rcases dig_cases j with h | h <;> rw [h] <;> norm_num

theorem geo : HasSum (fun i : ℕ => 7 * (1 / 10 : ℝ) ^ (i + 1)) (7 / 9) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num) (by norm_num)).mul_left (7 / 10)
  have e1 : (fun i : ℕ => 7 * (1 / 10 : ℝ) ^ (i + 1)) = fun i => 7 / 10 * (1 / 10) ^ i := by
    funext i
    ring
  have e2 : (7 / 9 : ℝ) = 7 / 10 * (1 - 1 / 10)⁻¹ := by norm_num
  rw [e1, e2]
  exact h

theorem term_le (M i : ℕ) : (dig (M + i) : ℝ) / 10 ^ (i + 1) ≤ 7 * (1 / 10 : ℝ) ^ (i + 1) := by
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (dig_le _) (by positivity)

theorem summ (M : ℕ) : Summable (fun i : ℕ => (dig (M + i) : ℝ) / 10 ^ (i + 1)) :=
  Summable.of_nonneg_of_le (fun i => by positivity) (term_le M) geo.summable

theorem r_nonneg (M : ℕ) : 0 ≤ r M := tsum_nonneg fun i => by positivity

theorem r_lt (M : ℕ) : r M < 1 := by
  have : r M ≤ 7 / 9 := hasSum_le (term_le M) (summ M).hasSum geo
  linarith

theorem r_succ (M : ℕ) : 10 * r M = dig M + r (M + 1) := by
  have h := (summ M).tsum_eq_zero_add
  have h2 : (∑' i : ℕ, (dig (M + (i + 1)) : ℝ) / 10 ^ (i + 1 + 1)) = r (M + 1) / 10 := by
    rw [r, ← tsum_div_const]
    congr 1
    funext i
    rw [show M + 1 + i = M + (i + 1) by ring]
    field_simp
    ring
  rw [h2] at h
  rw [r, h]
  simp only [add_zero, zero_add, pow_one]
  ring

theorem key (M : ℕ) : x * 10 ^ M = K M + r M := by
  induction M with
  | zero => simp [r, x, K]
  | succ M ih =>
    have h := r_succ M
    rw [pow_succ, ← mul_assoc, ih]
    simp only [K]
    push_cast
    linarith

theorem floor_eq (M : ℕ) : ⌊x * 10 ^ M⌋ = (K M : ℤ) := by
  rw [Int.floor_eq_iff, key]
  have h1 := r_nonneg M
  have h2 := r_lt M
  push_cast
  constructor <;> linarith

theorem digit_eq (n i : ℕ) : digit (10 ^ n) x i = K (n * (i + 1)) % 10 ^ n := by
  unfold digit
  have : (((10 ^ n : ℕ) : ℝ)) ^ (i + 1) = 10 ^ (n * (i + 1)) := by
    push_cast
    rw [← pow_mul]
  rw [this, floor_eq, Int.toNat_natCast]

theorem K_mod (M : ℕ) : K (M + 1) % 10 = dig M := by
  have := dig_cases M
  simp only [K]
  omega

theorem digit_ne (n i : ℕ) (hn : 1 ≤ n) : digit (10 ^ n) x i ≠ 1 := by
  rw [digit_eq]
  intro h
  have h1 : K (n * (i + 1)) % 10 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : n ≠ 0)), h]
  obtain ⟨M, hM⟩ : ∃ M, n * (i + 1) = M + 1 := ⟨n * (i + 1) - 1, by
    have : 1 ≤ n * (i + 1) := Nat.mul_pos hn (Nat.succ_pos i)
    omega⟩
  rw [hM, K_mod] at h1
  have := dig_cases M
  omega

end OMA.S_mo_485549.Proof

open OMA.S_mo_485549 OMA.S_mo_485549.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_485549.main := by
  intro n hn hnorm
  have h := hnorm 1 (fun _ => 1) (fun _ => Nat.one_lt_pow (by omega) (by norm_num))
  have h0 : (fun N : ℕ => (((Finset.range N).filter fun i => ∀ t : Fin 1, digit (10 ^ n) x (i + t) = 1).card : ℝ) / N) = fun _ => 0 := by
    funext N
    rw [Finset.filter_false_of_mem]
    · simp
    · intro i _ hi
      exact digit_ne n _ hn (hi 0)
  rw [h0] at h
  have := tendsto_nhds_unique h tendsto_const_nhds
  have hp : (0 : ℝ) < 1 / ((10 ^ n : ℕ) : ℝ) ^ 1 := by positivity
  linarith

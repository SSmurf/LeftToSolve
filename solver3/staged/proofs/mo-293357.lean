import OMAStatements.S_mo_293357
import Mathlib

open OMA.S_mo_293357 in
theorem OMA.solution : type_of% @OMA.S_mo_293357.main := by
  refine ⟨4, ?_⟩
  intro s s' hs1 _ _ hlt hgap
  have ha1 : Nat.sqrt s * Nat.sqrt s ≤ s := Nat.sqrt_le s
  have ha2 : s < (Nat.sqrt s + 1) * (Nat.sqrt s + 1) := Nat.lt_succ_sqrt s
  generalize Nat.sqrt s = a at ha1 ha2
  obtain ⟨r, rfl⟩ : ∃ r, s = a * a + r := ⟨s - a * a, by omega⟩
  have hr : r ≤ 2 * a := by nlinarith
  have hb1 : Nat.sqrt r * Nat.sqrt r ≤ r := Nat.sqrt_le r
  have hb2 : r < (Nat.sqrt r + 1) * (Nat.sqrt r + 1) := Nat.lt_succ_sqrt r
  generalize Nat.sqrt r = b at hb1 hb2
  have hu : s' ≤ a ^ 2 + (b + 1) ^ 2 := by
    by_contra hcon
    exact hgap (a ^ 2 + (b + 1) ^ 2) (by nlinarith) (not_le.1 hcon) ⟨a, b + 1, rfl⟩
  have hdiff : s' - (a * a + r) ≤ 2 * b + 1 := by
    have h1 : a ^ 2 + (b + 1) ^ 2 = a * a + (b * b + 2 * b + 1) := by ring
    omega
  have hb4 : b ^ 4 ≤ 4 * (a * a + r) := by
    have h1 : b * b ≤ 2 * a := hb1.trans hr
    have h2 : (b * b) * (b * b) ≤ (2 * a) * (2 * a) := Nat.mul_le_mul h1 h1
    nlinarith
  have hsR : (1 : ℝ) ≤ ((a * a + r : ℕ) : ℝ) := by exact_mod_cast hs1
  have ht1 : (1 : ℝ) ≤ ((a * a + r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hsR (by norm_num)
  have ht4 : (((a * a + r : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = ((a * a + r : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hb4R : (b : ℝ) ^ 4 ≤ 4 * ((a * a + r : ℕ) : ℝ) := by exact_mod_cast hb4
  have hdR : ((s' - (a * a + r) : ℕ) : ℝ) ≤ 2 * (b : ℝ) + 1 := by exact_mod_cast hdiff
  generalize ((a * a + r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) = t at ht1 ht4 ⊢
  rw [← ht4] at hb4R
  refine hdR.trans ?_
  by_contra hcon
  have hbt : 3 / 2 * t < (b : ℝ) := by linarith
  have h2 : 9 / 4 * t ^ 2 < (b : ℝ) ^ 2 := by nlinarith
  have h4 : 81 / 16 * t ^ 4 < (b : ℝ) ^ 4 := by nlinarith [sq_nonneg t]
  have ht0 : 0 < t ^ 4 := by positivity
  linarith

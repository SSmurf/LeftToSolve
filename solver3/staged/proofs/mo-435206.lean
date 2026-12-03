import OMAStatements.S_mo_435206
import Mathlib

namespace OMA.S_mo_435206.Proof
open OMA.S_mo_435206 Filter

theorem bT (n : ℕ) : b (fun _ => true) n = n := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    simp only [b, if_true, ih]
    push_cast
    ring

theorem aT (n : ℕ) : a 0 0 (fun _ => true) n = n + 1 := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    have hb : b (fun _ => true) (n + 1) = n + 1 := by
      rw [bT]
      push_cast
      ring
    simp only [a, ih, hb]
    rw [if_neg (by norm_num)]
    push_cast
    ring

theorem sumT (N : ℕ) : ∑ i ∈ Finset.range N, a 0 0 (fun _ => true) i = (N : ℝ) * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, aT]
    push_cast
    ring

theorem avT (N : ℕ) (hN : 1 ≤ N) : average 0 0 (fun _ => true) N = ((N : ℝ) + 1) / 2 := by
  have h : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [average, sumT]
  field_simp

end OMA.S_mo_435206.Proof

open OMA.S_mo_435206 OMA.S_mo_435206.Proof Filter in
theorem OMA.solution : type_of% @OMA.S_mo_435206.main := by
  rintro ⟨F, hF⟩
  have h := hF (1 / 2) 0 0 ⟨by norm_num, by norm_num, le_refl _, by norm_num, le_refl _⟩
    (fun _ => true) ⟨fun h => by norm_num at h, fun h => by norm_num at h⟩
  have ht : Tendsto (average 0 0 (fun _ => true)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [avT N hN]
    linarith
  exact not_tendsto_nhds_of_tendsto_atTop ht _ h

import OMAStatements.S_mo_333932
import Mathlib

namespace OMA.S_mo_333932.Proof
open OMA.S_mo_333932

theorem lin (A B W R : ℝ)
    (h : (A ≤ B ∧ ((W ≤ A ∧ R = A) ∨ (A ≤ W ∧ W ≤ B ∧ R = W) ∨ (B ≤ W ∧ R = B))) ∨
      (B ≤ A ∧ ((A ≤ W ∧ R = A) ∨ (B ≤ W ∧ W ≤ A ∧ R = W) ∨ (W ≤ B ∧ R = B)))) :
    max 0 R = max (min (max 0 A) (max 0 B)) (min (max (max 0 A) (max 0 B)) W) := by
  rcases h with ⟨h1, (⟨h2, rfl⟩ | ⟨h2, h3, rfl⟩ | ⟨h2, rfl⟩)⟩ |
      ⟨h1, (⟨h2, rfl⟩ | ⟨h2, h3, rfl⟩ | ⟨h2, rfl⟩)⟩ <;>
    simp only [max_def, min_def] <;> split_ifs <;> linarith

theorem key (a b lo hi z : ℝ) (h : lo ≤ hi) :
    relu (a * clip lo hi z + b) =
      clip (min (relu (a * lo + b)) (relu (a * hi + b)))
        (max (relu (a * lo + b)) (relu (a * hi + b))) (a * z + b) := by
  unfold relu
  show max 0 (a * clip lo hi z + b) = max _ (min _ (a * z + b))
  apply lin
  rcases le_total 0 a with ha | ha
  · left
    refine ⟨by have := mul_le_mul_of_nonneg_left h ha; linarith, ?_⟩
    rcases le_total z lo with hz | hz
    · left
      refine ⟨by have := mul_le_mul_of_nonneg_left hz ha; linarith, ?_⟩
      rw [clip, max_eq_left (le_trans (min_le_right _ _) hz)]
    · rcases le_total z hi with hz' | hz'
      · right; left
        refine ⟨by have := mul_le_mul_of_nonneg_left hz ha; linarith,
          by have := mul_le_mul_of_nonneg_left hz' ha; linarith, ?_⟩
        rw [clip, min_eq_right hz', max_eq_right hz]
      · right; right
        refine ⟨by have := mul_le_mul_of_nonneg_left hz' ha; linarith, ?_⟩
        rw [clip, min_eq_left hz', max_eq_right h]
  · right
    refine ⟨by have := mul_le_mul_of_nonpos_left h ha; linarith, ?_⟩
    rcases le_total z lo with hz | hz
    · left
      refine ⟨by have := mul_le_mul_of_nonpos_left hz ha; linarith, ?_⟩
      rw [clip, max_eq_left (le_trans (min_le_right _ _) hz)]
    · rcases le_total z hi with hz' | hz'
      · right; left
        refine ⟨by have := mul_le_mul_of_nonpos_left hz' ha; linarith,
          by have := mul_le_mul_of_nonpos_left hz ha; linarith, ?_⟩
        rw [clip, min_eq_right hz', max_eq_right hz]
      · right; right
        refine ⟨by have := mul_le_mul_of_nonpos_left hz' ha; linarith, ?_⟩
        rw [clip, min_eq_left hz', max_eq_right h]

theorem net (layers : List (ℝ × ℝ)) : ∀ (s : State) (x y : ℝ), s.lo ≤ s.hi → y = s.value x →
    layers.foldl (fun y p => relu (p.1 * y + p.2)) y = (layers.foldl State.step s).value x := by
  induction layers with
  | nil =>
    intro s x y _ hy
    simpa using hy
  | cons p rest ih =>
    intro s x y hs hy
    simp only [List.foldl_cons]
    apply ih (s.step p) x _ min_le_max
    rw [hy]
    show relu (p.1 * clip s.lo s.hi (s.slope * x + s.bias) + p.2) =
      clip (min (relu (p.1 * s.lo + p.2)) (relu (p.1 * s.hi + p.2)))
        (max (relu (p.1 * s.lo + p.2)) (relu (p.1 * s.hi + p.2)))
        (p.1 * s.slope * x + (p.1 * s.bias + p.2))
    rw [key _ _ _ _ _ hs]
    congr 1
    ring

theorem arct (x : ℝ) (hx : 0 < x) : Real.arctan (2 * x) < 2 * Real.arctan x := by
  rcases lt_or_ge x 1 with h | h
  · rw [Real.two_mul_arctan (by linarith) h, Real.arctan_lt_arctan_iff]
    have h1 : 0 < 1 - x ^ 2 := by nlinarith
    rw [lt_div_iff₀ h1]
    nlinarith [pow_pos hx 3]
  · have h1 := Real.arctan_lt_pi_div_two (2 * x)
    have h2 : Real.arctan 1 ≤ Real.arctan x := Real.arctan_le_arctan_iff.2 h
    rw [Real.arctan_one] at h2
    linarith

end OMA.S_mo_333932.Proof

open OMA.S_mo_333932 OMA.S_mo_333932.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_333932.main := by
  constructor
  · intro l r x layers hl hr
    apply net layers (initial l r) x x (le_trans hl hr)
    show x = clip l r (1 * x + 0)
    rw [one_mul, add_zero, clip, min_eq_right hr, max_eq_right hl]
  · intro s hs
    have h := arct (1 / s) (by positivity)
    have e : 2 * (1 / s) = 2 / s := by ring
    rw [e] at h
    unfold oneLayerMean
    rw [zero_div, Real.arctan_zero]
    have hpi := Real.pi_pos
    have : (Real.arctan (2 / s) - Real.arctan (1 / s)) / Real.pi <
        (Real.arctan (1 / s) - 0) / Real.pi := by
      apply div_lt_div_of_pos_right _ hpi
      linarith
    linarith

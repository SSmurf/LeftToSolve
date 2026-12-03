import OMAStatements.S_mo_247975
import Mathlib

namespace OMA.Aux247975

lemma aux (a b : ℝ) (hb : b ≠ 0) (hab : |a| < |b|) (p q : ℝ) (hq : q - p = b) :
    (0 ≤ a * b → p + a ∈ Set.uIcc p q) ∧ (a * b < 0 → q + a ∈ Set.uIcc p q) := by
  rw [abs_lt] at hab
  rcases lt_or_gt_of_ne hb with h | h
  · rw [abs_of_neg h] at hab
    constructor
    · intro h0
      have ha : a ≤ 0 := by
        by_contra hc
        push Not at hc
        nlinarith
      rw [Set.mem_uIcc]
      right
      constructor <;> linarith [hab.1, hab.2]
    · intro h0
      have ha : 0 ≤ a := by
        by_contra hc
        push Not at hc
        nlinarith
      rw [Set.mem_uIcc]
      right
      constructor <;> linarith [hab.1, hab.2]
  · rw [abs_of_pos h] at hab
    constructor
    · intro h0
      have ha : 0 ≤ a := nonneg_of_mul_nonneg_left h0 h
      rw [Set.mem_uIcc]
      left
      constructor <;> linarith [hab.1, hab.2]
    · intro h0
      have ha : a ≤ 0 := by
        by_contra hc
        push Not at hc
        nlinarith
      rw [Set.mem_uIcc]
      left
      constructor <;> linarith [hab.1, hab.2]

end OMA.Aux247975

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_247975.main := by
  rintro ⟨Φ, h₁, h₂, c1, c2, -, H⟩
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1' : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hh : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hd : h₂ 1 - h₂ (1/2) ≠ 0 := by
    intro h
    have e1 := H 1 h1' 1 h1'
    have e2 := H 1 h1' (1/2) hh
    have : h₂ 1 = h₂ (1/2) := by linarith
    rw [this] at e1
    rw [← e2] at e1
    norm_num at e1
  have hdpos : 0 < |h₂ 1 - h₂ (1/2)| := abs_pos.mpr hd
  obtain ⟨η, hη, hη2⟩ := Metric.continuousWithinAt_iff.mp (c1 0 h0) _ hdpos
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = min (η/2) 1 := ⟨_, rfl⟩
  have hxpos : 0 < x := by rw [hx]; exact lt_min (by positivity) one_pos
  have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hxpos.le, by rw [hx]; exact min_le_right _ _⟩
  have hxd : dist x 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hxpos]
    have := min_le_left (η/2) 1
    rw [← hx] at this
    linarith
  have hδ := hη2 hxI hxd
  rw [Real.dist_eq] at hδ
  have key : ∀ y0 ∈ Icc (0:ℝ) 1, ∀ y1 ∈ Icc (0:ℝ) 1,
      h₁ x + h₂ y0 = h₁ 0 + h₂ y1 → y0 = 0 := by
    intro y0 hy0 y1 hy1 e
    have e1 := H x hxI y0 hy0
    have e2 := H 0 h0 y1 hy1
    rw [e, ← e2] at e1
    rcases mul_eq_zero.mp (by linarith : x * y0 = 0) with h | h
    · exact absurd h hxpos.ne'
    · exact h
  have sub : uIcc (1/2:ℝ) 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have ivt := intermediate_value_uIcc (c2.mono sub)
  obtain ⟨A, B⟩ := OMA.Aux247975.aux (h₁ x - h₁ 0) (h₂ 1 - h₂ (1/2)) hd hδ (h₂ (1/2)) (h₂ 1) rfl
  by_cases hs : 0 ≤ (h₁ x - h₁ 0) * (h₂ 1 - h₂ (1/2))
  · obtain ⟨y1, hy1, e⟩ := ivt (A hs)
    have := key (1/2) hh y1 (sub hy1) (by linarith)
    norm_num at this
  · obtain ⟨y1, hy1, e⟩ := ivt (B (not_le.mp hs))
    have := key 1 h1' y1 (sub hy1) (by linarith)
    norm_num at this

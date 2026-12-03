import OMAStatements.S_mo_511838
import Mathlib

namespace OMA.S_mo_511838.Proof

lemma expand (c : ℕ → ℕ) : sumOf c 12 =
    ((13860 * c 2 + 9240 * c 3 + 6930 * c 4 + 5544 * c 5 + 4620 * c 6 + 3960 * c 7 +
      3465 * c 8 + 3080 * c 9 + 2772 * c 10 + 2520 * c 11 + 2310 * c 12 : ℕ) : ℚ) / 27720 := by
  have hI : Finset.Icc 2 12 = Finset.Ico 2 13 := by ext x; simp; omega
  rw [sumOf, hI, Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

lemma m11 (x K : ℕ) (h : x + 11 * K = 27720) : x % 11 = 0 := by omega

lemma m7 (x K : ℕ) (h : x + 7 * K = 27720) : x % 7 = 0 := by omega

lemma hl10 (a b d e f g i j k l m r : ℕ) (hr1 : 1 ≤ r)
    (E : 13860 * a + 9240 * b + 6930 * d + 5544 * e + 4620 * f + 3960 * g +
      3465 * i + 3080 * j + 2772 * k + 2520 * l + 2310 * m + r = 27720) :
    l ≤ 10 ∧ g ≤ 6 ∧ (l + r) % 11 = 0 ∧ (5 * g + r) % 7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    linarith
  · by_contra hc
    push Not at hc
    linarith
  · exact m11 (l + r)
      (1260 * a + 840 * b + 630 * d + 504 * e + 420 * f + 360 * g + 315 * i + 280 * j + 252 * k +
        229 * l + 210 * m) (by linarith)
  · exact m7 (5 * g + r)
      (1980 * a + 1320 * b + 990 * d + 792 * e + 660 * f + 565 * g + 495 * i + 440 * j + 396 * k +
        360 * l + 330 * m) (by linarith)

lemma gap1 (a b d e f g i j k l m : ℕ)
    (E : 13860 * a + 9240 * b + 6930 * d + 5544 * e + 4620 * f + 3960 * g +
      3465 * i + 3080 * j + 2772 * k + 2520 * l + 2310 * m + 1 = 27720) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := hl10 a b d e f g i j k l m 1 (by norm_num) E
  have hl : l = 10 := by clear E h2 h4; omega
  have hg : g = 4 := by clear E h1 h3; omega
  subst hl hg
  linarith

lemma gap2 (a b d e f g i j k l m : ℕ)
    (E : 13860 * a + 9240 * b + 6930 * d + 5544 * e + 4620 * f + 3960 * g +
      3465 * i + 3080 * j + 2772 * k + 2520 * l + 2310 * m + 2 = 27720) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := hl10 a b d e f g i j k l m 2 (by norm_num) E
  have hl : l = 9 := by clear E h2 h4; omega
  have hg : g = 1 := by clear E h1 h3; omega
  subst hl hg
  have za : a = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zb : b = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zd : d = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have ze : e = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zf : f = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zi : i = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zj : j = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zk : k = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zm : m = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  subst za zb zd ze zf zi zj zk zm
  norm_num at E

lemma gap3 (a b d e f g i j k l m : ℕ)
    (E : 13860 * a + 9240 * b + 6930 * d + 5544 * e + 4620 * f + 3960 * g +
      3465 * i + 3080 * j + 2772 * k + 2520 * l + 2310 * m + 3 = 27720) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := hl10 a b d e f g i j k l m 3 (by norm_num) E
  have hl : l = 8 := by clear E h2 h4; omega
  have hg : g = 5 := by clear E h1 h3; omega
  subst hl hg
  linarith

lemma gap4 (a b d e f g i j k l m : ℕ)
    (E : 13860 * a + 9240 * b + 6930 * d + 5544 * e + 4620 * f + 3960 * g +
      3465 * i + 3080 * j + 2772 * k + 2520 * l + 2310 * m + 4 = 27720) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := hl10 a b d e f g i j k l m 4 (by norm_num) E
  have hl : l = 7 := by clear E h2 h4; omega
  have hg : g = 2 := by clear E h1 h3; omega
  subst hl hg
  have za : a = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zb : b = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zd : d = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have ze : e = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zf : f = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zi : i = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zj : j = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zk : k = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zm : m = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  subst za zb zd ze zf zi zj zk zm
  norm_num at E

lemma gap5 (a b d e f g i j k l m : ℕ)
    (E : 13860 * a + 9240 * b + 6930 * d + 5544 * e + 4620 * f + 3960 * g +
      3465 * i + 3080 * j + 2772 * k + 2520 * l + 2310 * m + 5 = 27720) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := hl10 a b d e f g i j k l m 5 (by norm_num) E
  have hl : l = 6 := by clear E h2 h4; omega
  have hg : g = 6 := by clear E h1 h3; omega
  subst hl hg
  linarith

lemma gap6 (a b d e f g i j k l m : ℕ)
    (E : 13860 * a + 9240 * b + 6930 * d + 5544 * e + 4620 * f + 3960 * g +
      3465 * i + 3080 * j + 2772 * k + 2520 * l + 2310 * m + 6 = 27720) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := hl10 a b d e f g i j k l m 6 (by norm_num) E
  have hl : l = 5 := by clear E h2 h4; omega
  have hg : g = 3 := by clear E h1 h3; omega
  subst hl hg
  have za : a = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zb : b = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zd : d = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have ze : e = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zf : f = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  have zi : i = 0 := by
    by_contra hc
    have := Nat.pos_of_ne_zero hc
    linarith
  subst za zb zd ze zf zi
  have h9 : j ≤ 1 := by
    by_contra hc
    push Not at hc
    linarith
  have h10 : k ≤ 1 := by
    by_contra hc
    push Not at hc
    linarith
  have h12 : m ≤ 1 := by
    by_contra hc
    push Not at hc
    linarith
  interval_cases j <;> interval_cases k <;> interval_cases m <;> norm_num at E

lemma gap (a b d e f g i j k l m r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 6)
    (E : 13860 * a + 9240 * b + 6930 * d + 5544 * e + 4620 * f + 3960 * g +
      3465 * i + 3080 * j + 2772 * k + 2520 * l + 2310 * m + r = 27720) : False := by
  interval_cases r
  · exact gap1 a b d e f g i j k l m E
  · exact gap2 a b d e f g i j k l m E
  · exact gap3 a b d e f g i j k l m E
  · exact gap4 a b d e f g i j k l m E
  · exact gap5 a b d e f g i j k l m E
  · exact gap6 a b d e f g i j k l m E

end OMA.S_mo_511838.Proof

open OMA.S_mo_511838 OMA.S_mo_511838.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_511838.main := by
  constructor
  · rw [expand]
    norm_num [best]
  · intro c h
    rw [expand] at h ⊢
    rw [div_lt_one (by norm_num)] at h
    have h' : 13860 * c 2 + 9240 * c 3 + 6930 * c 4 + 5544 * c 5 + 4620 * c 6 + 3960 * c 7 +
      3465 * c 8 + 3080 * c 9 + 2772 * c 10 + 2520 * c 11 + 2310 * c 12 < 27720 := by
      exact_mod_cast h
    have h2 : 13860 * c 2 + 9240 * c 3 + 6930 * c 4 + 5544 * c 5 + 4620 * c 6 + 3960 * c 7 +
      3465 * c 8 + 3080 * c 9 + 2772 * c 10 + 2520 * c 11 + 2310 * c 12 ≤ 27713 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt h'
      exact gap (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11) (c 12) (r + 1)
        (by linarith) (by linarith) (by linarith)
    have h3 : ((13860 * c 2 + 9240 * c 3 + 6930 * c 4 + 5544 * c 5 + 4620 * c 6 + 3960 * c 7 +
      3465 * c 8 + 3080 * c 9 + 2772 * c 10 + 2520 * c 11 + 2310 * c 12 : ℕ) : ℚ) ≤ 27713 := by
      exact_mod_cast h2
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith

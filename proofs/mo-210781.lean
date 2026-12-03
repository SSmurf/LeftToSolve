import OMAStatements.S_mo_210781
import Mathlib

namespace OMA.Aux210781

lemma lat (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ 2 ∨ q ≠ 2) :
    1 ≤ ((p : ℝ) - 2) ^ 2 + ((q : ℝ) - 2) ^ 2 := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  rcases hne with h | h
  · have : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
    nlinarith [sq_nonneg ((q : ℝ) - 2)]
  · have : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
    nlinarith [sq_nonneg ((p : ℝ) - 2)]

lemma small (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ 2 ∨ q ≠ 2)
    (h : ((p : ℝ) - 2) ^ 2 + ((q : ℝ) - 2) ^ 2 < 2) :
    (p = 3 ∧ q = 2) ∨ (p = 2 ∧ q = 3) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hp3 : p ≤ 3 := by
    by_contra hcon
    have : (4 : ℝ) ≤ p := by exact_mod_cast (by omega : 4 ≤ p)
    nlinarith [sq_nonneg ((q : ℝ) - 2)]
  have hq3 : q ≤ 3 := by
    by_contra hcon
    have : (4 : ℝ) ≤ q := by exact_mod_cast (by omega : 4 ≤ q)
    nlinarith [sq_nonneg ((p : ℝ) - 2)]
  have hnot : ¬ (p = 3 ∧ q = 3) := by
    rintro ⟨rfl, rfl⟩
    norm_num at h
  omega

lemma lat2 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ 2 ∨ q ≠ 2) :
    (1 : ℝ) ≤ ((p : ℝ) - 2 * q + 2) ^ 2 := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hz : (p : ℤ) - 2 * q + 2 ≠ 0 := by
    intro h
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · omega
  have h1 : (1 : ℤ) ≤ ((p : ℤ) - 2 * q + 2) ^ 2 := by
    rcases lt_or_gt_of_ne hz with h | h
    · nlinarith
    · nlinarith
  exact_mod_cast h1

lemma H (R ε a b x y c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < a ^ 2 + b ^ 2) (hxy : x ^ 2 + y ^ 2 ≤ R ^ 2)
    (hc : (x * b - y * a) ^ 2 ≤ c * (a ^ 2 + b ^ 2)) (hcε : c ≤ ε ^ 2) :
    ∃ t : ℝ, 0 ≤ t ∧ (t * a) ^ 2 + (t * b) ^ 2 ≤ R ^ 2 ∧
      (x - t * a) ^ 2 + (y - t * b) ^ 2 ≤ ε ^ 2 := by
  refine ⟨(x * a + y * b) / (a ^ 2 + b ^ 2),
    div_nonneg (add_nonneg (mul_nonneg hx ha) (mul_nonneg hy hb)) hs.le, ?_, ?_⟩
  · have e : ((x * a + y * b) / (a ^ 2 + b ^ 2) * a) ^ 2 + ((x * a + y * b) / (a ^ 2 + b ^ 2) * b) ^ 2
        = (x * a + y * b) ^ 2 / (a ^ 2 + b ^ 2) := by
      field_simp
    rw [e, div_le_iff₀ hs]
    nlinarith [sq_nonneg (x * b - y * a), mul_le_mul_of_nonneg_right hxy hs.le]
  · have e : (x - (x * a + y * b) / (a ^ 2 + b ^ 2) * a) ^ 2
        + (y - (x * a + y * b) / (a ^ 2 + b ^ 2) * b) ^ 2
        = (x * b - y * a) ^ 2 / (a ^ 2 + b ^ 2) := by
      field_simp
      ring
    rw [e, div_le_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_right hcε hs.le]

end OMA.Aux210781

open OMA.S_mo_210781 OMA.Aux210781 in
theorem OMA.solution : type_of% @OMA.S_mo_210781.main := by
  intro R ε hR hε
  constructor
  · intro hB
    have h1 : 1 ≤ R := by
      obtain ⟨p, q, hp, hq, hne, hdist, -⟩ := hB 1 0 zero_le_one le_rfl (by norm_num)
      have key := lat p q hp hq hne
      nlinarith
    refine ⟨h1, ?_⟩
    split_ifs with hR2
    · obtain ⟨p, q, hp, hq, hne, hdist, t, ht, -, hd⟩ :=
        hB 1 1 zero_le_one zero_le_one (by norm_num)
      rcases small p q hp hq hne (by linarith) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · push_cast at hd
        nlinarith [sq_nonneg (2 * t - 1)]
      · push_cast at hd
        nlinarith [sq_nonneg (2 * t - 1)]
    · obtain ⟨p, q, hp, hq, hne, hdist, t, ht, -, hd⟩ :=
        hB 2 1 (by norm_num) zero_le_one (by norm_num)
      have key := lat2 p q hp hq hne
      have e : 5 * ((((p : ℝ) - 2) - t * 2) ^ 2 + (((q : ℝ) - 2) - t * 1) ^ 2)
          = ((p : ℝ) - 2 * q + 2) ^ 2 + (2 * ((p : ℝ) - 2) + ((q : ℝ) - 2) - 5 * t) ^ 2 := by
        ring
      nlinarith [sq_nonneg (2 * ((p : ℝ) - 2) + ((q : ℝ) - 2) - 5 * t)]
  · rintro ⟨h1, hcond⟩ a b ha hb hab
    have hs : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b), mul_pos hab hab]
    have hR1 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
    have P10 : ∀ c : ℝ, b ^ 2 ≤ c * (a ^ 2 + b ^ 2) → c ≤ ε ^ 2 →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p ≠ 2 ∨ q ≠ 2) ∧
        ((p : ℝ) - 2) ^ 2 + ((q : ℝ) - 2) ^ 2 ≤ R ^ 2 ∧
        ∃ t : ℝ, 0 ≤ t ∧ (t * a) ^ 2 + (t * b) ^ 2 ≤ R ^ 2 ∧
          (((p : ℝ) - 2) - t * a) ^ 2 + (((q : ℝ) - 2) - t * b) ^ 2 ≤ ε ^ 2 := by
      intro c hc hcε
      obtain ⟨t, ht, h2, h3⟩ := H R ε a b 1 0 c ha hb zero_le_one le_rfl hs (by nlinarith)
        (by nlinarith) hcε
      refine ⟨3, 2, by norm_num, by norm_num, by norm_num, by push_cast; nlinarith, t, ht, h2, ?_⟩
      refine le_of_eq_of_le ?_ h3
      push_cast
      ring
    have P01 : ∀ c : ℝ, a ^ 2 ≤ c * (a ^ 2 + b ^ 2) → c ≤ ε ^ 2 →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p ≠ 2 ∨ q ≠ 2) ∧
        ((p : ℝ) - 2) ^ 2 + ((q : ℝ) - 2) ^ 2 ≤ R ^ 2 ∧
        ∃ t : ℝ, 0 ≤ t ∧ (t * a) ^ 2 + (t * b) ^ 2 ≤ R ^ 2 ∧
          (((p : ℝ) - 2) - t * a) ^ 2 + (((q : ℝ) - 2) - t * b) ^ 2 ≤ ε ^ 2 := by
      intro c hc hcε
      obtain ⟨t, ht, h2, h3⟩ := H R ε a b 0 1 c ha hb le_rfl zero_le_one hs (by nlinarith)
        (by nlinarith) hcε
      refine ⟨2, 3, by norm_num, by norm_num, by norm_num, by push_cast; nlinarith, t, ht, h2, ?_⟩
      refine le_of_eq_of_le ?_ h3
      push_cast
      ring
    split_ifs at hcond with hR2
    · rcases le_total b a with hba | hab'
      · exact P10 (1 / 2) (by nlinarith) (by linarith)
      · exact P01 (1 / 2) (by nlinarith) (by linarith)
    · by_cases h2b : 2 * b ≤ a
      · exact P10 (1 / 5)
          (by nlinarith [mul_nonneg (sub_nonneg.mpr h2b) (add_nonneg ha (mul_nonneg zero_le_two hb))])
          (by linarith)
      by_cases h2a : 2 * a ≤ b
      · exact P01 (1 / 5)
          (by nlinarith [mul_nonneg (sub_nonneg.mpr h2a) (add_nonneg hb (mul_nonneg zero_le_two ha))])
          (by linarith)
      push_neg at h2b h2a
      obtain ⟨t, ht, h2, h3⟩ := H R ε a b 1 1 (1 / 5) ha hb zero_le_one zero_le_one hs
        (by nlinarith)
        (by nlinarith [mul_nonneg (sub_nonneg.mpr h2b.le) (sub_nonneg.mpr h2a.le)])
        (by linarith)
      refine ⟨3, 3, by norm_num, by norm_num, by norm_num, by push_cast; nlinarith, t, ht, h2, ?_⟩
      refine le_of_eq_of_le ?_ h3
      push_cast
      ring

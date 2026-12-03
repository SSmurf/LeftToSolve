import OMAStatements.S_mo_446017
import Mathlib

namespace OMA.Aux446017

noncomputable def b (K t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | (n+2) => (K * b K t n + 2 * b K t (n+1)) / (((n:ℝ)+3) * ((n:ℝ)+2))

lemma b_succ_succ (K t : ℝ) (n : ℕ) :
    b K t (n+2) = (K * b K t n + 2 * b K t (n+1)) / (((n:ℝ)+3) * ((n:ℝ)+2)) := by
  rw [b]

lemma bpos (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) : ∀ n, 0 < b K t n ∧ 0 < b K t (n+1) := by
  intro n
  induction n with
  | zero => exact ⟨by simp [b], by simpa [b] using ht⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show 0 < b K t (n+2)
    rw [b_succ_succ]
    apply div_pos
    · have := mul_nonneg hK ih.1.le
      linarith [ih.2]
    · positivity

lemma bbound (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) :
    ∀ n, b K t n ≤ (K + 2*t + 2)^n / ((n+1).factorial : ℝ) ∧
      b K t (n+1) ≤ (K + 2*t+2)^(n+1) / ((n+2).factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    constructor
    · simp [b]
    · simp [b, Nat.factorial]; linarith
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = K + 2*t + 2 := ⟨_, rfl⟩
    rw [← hM] at ih ⊢
    have hM2 : 2 ≤ M := by rw [hM]; linarith
    have hMK : K + 2 ≤ M := by rw [hM]; linarith
    obtain ⟨F, hF⟩ : ∃ F : ℝ, F = ((n+1).factorial : ℝ) := ⟨_, rfl⟩
    have hFpos : 0 < F := by rw [hF]; positivity
    have f2 : ((n+2).factorial : ℝ) = (n+2) * F := by
      rw [hF, Nat.factorial_succ (n+1)]; push_cast; ring
    have f3 : ((n+1+2).factorial : ℝ) = (n+3) * ((n+2) * F) := by
      rw [← f2, show n+1+2 = (n+2)+1 from rfl, Nat.factorial_succ (n+2)]; push_cast; ring
    rw [f3]
    rw [← hF, f2] at ih
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = M^n / F := ⟨_, rfl⟩
    have hPpos : 0 ≤ P := by
      rw [hP]; exact div_nonneg (pow_nonneg (by linarith) _) hFpos.le
    rw [← hP] at h1
    have h2' : b K t (n+1) ≤ P * M / (n+2) := by
      have e : M^(n+1) / ((n+2) * F) = P * M / (n+2) := by
        rw [hP]; field_simp; ring
      rw [← e]; exact h2
    have h2'' : 2 * b K t (n+1) ≤ P * M := by
      have hPM : 0 ≤ P * M := mul_nonneg hPpos (by linarith)
      have h22 : P * M / (n+2) ≤ P * M / 2 :=
        div_le_div_of_nonneg_left hPM (by norm_num) (by
          have : (0:ℝ) ≤ n := Nat.cast_nonneg n
          linarith)
      linarith
    have e : M^(n+1+1) / ((n+3) * ((n+2) * F)) = (P * M^2) / (((n:ℝ)+3) * ((n:ℝ)+2)) := by
      rw [hP]; field_simp; ring
    show b K t (n+2) ≤ _
    rw [e, b_succ_succ]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hq : 0 ≤ M^2 - K - M := by nlinarith
    have := mul_nonneg hPpos hq
    have := mul_le_mul_of_nonneg_left h1 hK
    nlinarith

end OMA.Aux446017

open OMA.Aux446017 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_446017.main := by
  intro K t hK ht
  have hb := bpos K t hK ht
  have hbd := bbound K t hK ht
  have habs : ∀ n, |(-1:ℝ)^n * b K t n| = b K t n := by
    intro n
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hb n).1]
  refine ⟨fun n => (-1)^n * b K t n, by simp [b], by simp [b], ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    show ((n:ℝ)+3)*(n+2) * ((-1)^(n+2) * b K t (n+2)) + 2 * ((-1)^(n+1) * b K t (n+1))
      = K * ((-1)^n * b K t n)
    rw [b_succ_succ]
    have h3 : ((n:ℝ)+3) ≠ 0 := by positivity
    have h2 : ((n:ℝ)+2) ≠ 0 := by positivity
    field_simp
    ring
  · intro n
    show 0 < (-1:ℝ)^n * ((-1)^n * b K t n)
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simpa using (hb n).1
  · intro n
    show |(-1:ℝ)^n * b K t n| ≤ _
    rw [habs]; exact (hbd n).1
  · show Tendsto (fun n : ℕ => |(-1:ℝ)^n * b K t n| ^ ((n:ℝ)⁻¹)) atTop (𝓝 0)
    simp only [habs]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = K + 2*t + 2 := ⟨_, rfl⟩
    rw [← hM] at hbd
    have hMpos : 0 < M := by rw [hM]; linarith
    have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop (M/(ε/2))
    have hev := hlim.eventually (gt_mem_nhds (zero_lt_one))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : n ≠ 0 := by
      have := le_trans (le_max_right N 1) hn
      omega
    have h1 := hN n hnN
    have hbn := (hbd n).1
    have hfpos : (0:ℝ) < (n.factorial : ℝ) := by positivity
    have hle : b K t n ≤ (ε/2)^n := by
      have s1 : M^n / ((n+1).factorial : ℝ) ≤ M^n / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg hMpos.le _) hfpos
          (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ n)))
      have s2 : M^n / (n.factorial : ℝ) = (ε/2)^n * ((M/(ε/2))^n / (n.factorial : ℝ)) := by
        have he : (ε/2)^n * (M/(ε/2))^n = M^n := by
          rw [← mul_pow]; congr 1; field_simp
        rw [← he]; ring
      have s3 : (ε/2)^n * ((M/(ε/2))^n / (n.factorial : ℝ)) ≤ (ε/2)^n * 1 :=
        mul_le_mul_of_nonneg_left h1.le (by positivity)
      linarith
    have hroot : b K t n ^ ((n:ℝ)⁻¹) ≤ ε/2 := by
      calc b K t n ^ ((n:ℝ)⁻¹) ≤ ((ε/2)^n) ^ ((n:ℝ)⁻¹) :=
            Real.rpow_le_rpow (hb n).1.le hle (by positivity)
        _ = ε/2 := Real.pow_rpow_inv_natCast (by positivity) hn1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hb n).1.le _)]
    linarith
  · show |(-1:ℝ)^2 * b K t 2| / |(-1:ℝ)^1 * b K t 1| = _
    rw [habs, habs]
    have e2 : b K t 2 = (K + 2*t)/6 := by
      rw [show (2:ℕ) = 0+2 from rfl, b_succ_succ]
      simp [b]; norm_num
    have e1 : b K t 1 = t := by simp [b]
    rw [e2, e1]
    field_simp

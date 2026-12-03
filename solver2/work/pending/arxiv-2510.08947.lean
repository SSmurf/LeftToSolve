import OMAStatements.S_arxiv_2510_08947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_08947.main := by
  intro d α q τ hd hα hq hqlt h0 hrec
  have hD : (0 : ℝ) < (d : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hqD : q * ((d : ℝ) - 2) < (d : ℝ) - α := (lt_div_iff₀ hD).mp hqlt
  have hδ : 0 < τ 1 - τ 0 := by
    rw [hrec 0, h0]
    nlinarith
  have hdiff : ∀ j, τ (j + 1) - τ j = q ^ j * (τ 1 - τ 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e : τ (j + 1 + 1) - τ (j + 1) = q * (τ (j + 1) - τ j) := by
        rw [hrec (j + 1), hrec j]
        ring
      rw [e, ih, pow_succ]
      ring
  have hmono : StrictMono τ := strictMono_nat_of_lt_succ fun j => by
    have h1 := hdiff j
    have h2 : 0 < q ^ j * (τ 1 - τ 0) := mul_pos (pow_pos hq j) hδ
    linarith
  refine ⟨hmono, fun t ht hcond => ?_⟩
  have hex : ∃ j, t ≤ τ j := by
    by_cases hq1 : q < 1
    · have hLt' := hcond hq1
      obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (2 - α) / (1 - q) := ⟨_, rfl⟩
      rw [← hLdef] at hLt'
      have h1q : (0 : ℝ) < 1 - q := by linarith
      have hLe : L * (1 - q) = 2 - α := by
        rw [hLdef]
        field_simp
      have hform : ∀ j, τ j = L + q ^ j * (τ 0 - L) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [hrec j, ih, pow_succ]
          linear_combination (-1 : ℝ) * hLe
      have hLτ : τ 0 < L := lt_trans ht hLt'
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
        (div_pos (sub_pos.mpr hLt') (sub_pos.mpr hLτ)) hq1
      refine ⟨j, ?_⟩
      rw [hform j]
      have h2 : q ^ j * (L - τ 0) < L - t := by rwa [lt_div_iff₀ (sub_pos.mpr hLτ)] at hj
      linarith
    · have hq1' : 1 ≤ q := not_lt.mp hq1
      have hlow : ∀ j : ℕ, τ 0 + j * (τ 1 - τ 0) ≤ τ j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have h1 := hdiff j
          have h2 : 1 ≤ q ^ j := one_le_pow₀ hq1'
          have h3 : (τ 1 - τ 0) ≤ q ^ j * (τ 1 - τ 0) := by nlinarith
          push_cast
          linarith
      obtain ⟨j, hj⟩ := exists_nat_ge ((t - τ 0) / (τ 1 - τ 0))
      refine ⟨j, ?_⟩
      have h1 := hlow j
      rw [div_le_iff₀ hδ] at hj
      linarith
  classical
  have hfind := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hfind
    linarith
  refine ⟨Nat.find hex, Nat.one_le_iff_ne_zero.mpr hne, hfind, ?_⟩
  have hmin := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
  exact not_le.mp hmin

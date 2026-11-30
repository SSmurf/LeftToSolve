import OMAStatements.S_mo_389354
import Mathlib

open OMA.S_mo_389354 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389354.main) := by
  intro h
  have hL : ∃ lam k : ℝ, 1 ≤ lam ∧ 0 ≤ k ∧
      IsCDPQuasiGeodesic lam k (fun _ : ℝ => (0:ℝ)) := by
    refine ⟨1, 0, le_rfl, le_rfl, ?_⟩
    intro a' b' _
    rw [eVariationOn.constant_on (by
      rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
      rfl)]
    exact bot_le
  obtain ⟨lam, ε, hlam, hε, hBH⟩ := (h ℝ (fun _ => 0) continuous_const).1 hL
  have h1 := (hBH 0 (lam * (ε + 1))).1
  simp only [dist_self] at h1
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at h1
  have hpos : 0 < lam := by linarith
  have h2 : 1 / lam * (lam * (ε + 1)) = ε + 1 := by field_simp
  linarith

import OMAStatements.S_mo_196356

namespace P196356

open MeasureTheory

lemma young (ψ : ℝ → ℝ) (x y : ℝ) (h : OMA.S_mo_196356.conj ψ y ≠ ⊤) :
    x * y ≤ ψ x + (OMA.S_mo_196356.conj ψ y).toReal := by
  have h1 : ((x * y - ψ x : ℝ) : EReal) ≤ OMA.S_mo_196356.conj ψ y :=
    le_iSup (fun x : ℝ => ((x * y - ψ x : ℝ) : EReal)) x
  have h2 : OMA.S_mo_196356.conj ψ y ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1
  have h3 : x * y - ψ x ≤ (OMA.S_mo_196356.conj ψ y).toReal := by
    rw [← EReal.coe_toReal h h2] at h1
    exact EReal.coe_le_coe_iff.1 h1
  linarith

lemma key {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (ψ : ℝ → ℝ) (X Y : Ω → ℝ) (a b : ℝ)
    (ha : OMA.S_mo_196356.Admissible μ (fun x => (ψ x : EReal)) X a)
    (hb : OMA.S_mo_196356.Admissible μ (OMA.S_mo_196356.conj ψ) Y b) :
    ∫ ω, X ω * Y ω ∂μ ≤ 2 * a * b := by
  obtain ⟨ha0, -, haI, ha1⟩ := ha
  obtain ⟨hb0, hbT, hbI, hb1⟩ := hb
  simp only [EReal.toReal_coe] at haI ha1
  have ha0' : a ≠ 0 := ha0.ne'
  have hb0' : b ≠ 0 := hb0.ne'
  by_cases hI : Integrable (fun ω => X ω * Y ω) μ
  · have hpt : ∀ᵐ ω ∂μ, X ω * Y ω ≤
        a * b * (ψ (X ω / a) + (OMA.S_mo_196356.conj ψ (Y ω / b)).toReal) := by
      filter_upwards [hbT] with ω hω
      have hy := young ψ (X ω / a) (Y ω / b) hω
      have e : X ω * Y ω = a * b * (X ω / a * (Y ω / b)) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hy (by positivity)
    have hint2 : Integrable (fun ω => a * b *
        (ψ (X ω / a) + (OMA.S_mo_196356.conj ψ (Y ω / b)).toReal)) μ :=
      (haI.add hbI).const_mul (a * b)
    calc ∫ ω, X ω * Y ω ∂μ
        ≤ ∫ ω, a * b * (ψ (X ω / a) + (OMA.S_mo_196356.conj ψ (Y ω / b)).toReal) ∂μ :=
          integral_mono_ae hI hint2 hpt
      _ = a * b * (∫ ω, ψ (X ω / a) ∂μ +
            ∫ ω, (OMA.S_mo_196356.conj ψ (Y ω / b)).toReal ∂μ) := by
          rw [integral_const_mul, integral_add haI hbI]
      _ ≤ a * b * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add ha1 hb1) (by positivity)
      _ = 2 * a * b := by ring
  · rw [integral_undef hI]
    positivity

end P196356

/-- Young's inequality `x y ≤ ψ x + ψ* y` (from the definition of `ψ*` as a supremum) applied
to `X / a` and `Y / b` for admissible `a, b` gives `E[X Y] ≤ 2 a b`; taking infima over `a`
and `b` gives the bound. -/
theorem OMA.solution : type_of% @OMA.S_mo_196356.main := by
  intro Ω _ μ _ ψ _ _ _ X Y _ _ hA hB
  unfold OMA.S_mo_196356.orliczNorm
  have hk : ∀ a ∈ {c : ℝ | OMA.S_mo_196356.Admissible μ (fun x => (ψ x : EReal)) X c},
      ∀ b ∈ {c : ℝ | OMA.S_mo_196356.Admissible μ (OMA.S_mo_196356.conj ψ) Y c},
      ∫ ω, X ω * Y ω ∂μ ≤ 2 * a * b :=
    fun a ha b hb => P196356.key μ ψ X Y a b ha hb
  have hA0 : 0 ≤ sInf {c : ℝ | OMA.S_mo_196356.Admissible μ (fun x => (ψ x : EReal)) X c} :=
    Real.sInf_nonneg (fun c hc => hc.1.le)
  have hB0 : 0 ≤ sInf {c : ℝ | OMA.S_mo_196356.Admissible μ (OMA.S_mo_196356.conj ψ) Y c} :=
    Real.sInf_nonneg (fun c hc => hc.1.le)
  by_cases hI : ∫ ω, X ω * Y ω ∂μ ≤ 0
  · have : 0 ≤ 2 * sInf {c : ℝ | OMA.S_mo_196356.Admissible μ (fun x => (ψ x : EReal)) X c} *
        sInf {c : ℝ | OMA.S_mo_196356.Admissible μ (OMA.S_mo_196356.conj ψ) Y c} := by
      positivity
    linarith
  · push Not at hI
    obtain ⟨b1, hb1⟩ := hB
    have h1 : ∀ b ∈ {c : ℝ | OMA.S_mo_196356.Admissible μ (OMA.S_mo_196356.conj ψ) Y c},
        (∫ ω, X ω * Y ω ∂μ) / (2 * b) ≤
          sInf {c : ℝ | OMA.S_mo_196356.Admissible μ (fun x => (ψ x : EReal)) X c} := by
      intro b hb
      apply le_csInf hA
      intro a ha
      have h3 := hk a ha b hb
      have hb0 : 0 < b := hb.1
      rw [div_le_iff₀ (by positivity)]
      calc (∫ ω, X ω * Y ω ∂μ) ≤ 2 * a * b := h3
        _ = a * (2 * b) := by ring
    have hApos : 0 < sInf {c : ℝ | OMA.S_mo_196356.Admissible μ (fun x => (ψ x : EReal)) X c} := by
      have h3 := h1 b1 hb1
      have hb0 : 0 < b1 := hb1.1
      have h4 : 0 < (∫ ω, X ω * Y ω ∂μ) / (2 * b1) := by positivity
      linarith
    have h2 : (∫ ω, X ω * Y ω ∂μ) /
          (2 * sInf {c : ℝ | OMA.S_mo_196356.Admissible μ (fun x => (ψ x : EReal)) X c}) ≤
        sInf {c : ℝ | OMA.S_mo_196356.Admissible μ (OMA.S_mo_196356.conj ψ) Y c} := by
      apply le_csInf ⟨b1, hb1⟩
      intro b hb
      have hb0 : 0 < b := hb.1
      have h3 := h1 b hb
      rw [div_le_iff₀ (by positivity)] at h3
      rw [div_le_iff₀ (by positivity)]
      calc (∫ ω, X ω * Y ω ∂μ) ≤
          sInf {c : ℝ | OMA.S_mo_196356.Admissible μ (fun x => (ψ x : EReal)) X c} * (2 * b) := h3
        _ = b * (2 * sInf {c : ℝ | OMA.S_mo_196356.Admissible μ (fun x => (ψ x : EReal)) X c}) := by
          ring
    rw [div_le_iff₀ (by positivity)] at h2
    calc (∫ ω, X ω * Y ω ∂μ) ≤
        sInf {c : ℝ | OMA.S_mo_196356.Admissible μ (OMA.S_mo_196356.conj ψ) Y c} *
          (2 * sInf {c : ℝ | OMA.S_mo_196356.Admissible μ (fun x => (ψ x : EReal)) X c}) := h2
      _ = _ := by ring

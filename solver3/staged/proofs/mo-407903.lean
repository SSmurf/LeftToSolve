import OMAStatements.S_mo_407903
import Mathlib

namespace OMA.S_mo_407903.Proof

open ContinuousLinearMap

open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma half_nonneg : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  exact Complex.zero_le_real.2 (by norm_num)

lemma conj_pos {T S : H →L[ℂ] H} (hT : T.IsPositive) (hS : IsSelfAdjoint S) :
    (S * T * S).IsPositive := by
  have h := hT.adjoint_conj S
  rw [hS.adjoint_eq] at h
  rw [mul_assoc]
  exact h

lemma sq_pos {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) : (S * S).IsPositive := by
  have h := isPositive_adjoint_comp_self S
  rwa [hS.adjoint_eq] at h

lemma one_sub_sq_pos {h : H →L[ℂ] H} (hP : (1 - h).IsPositive) (hQ : (h + 1).IsPositive) :
    (1 - h * h).IsPositive := by
  have e2 : (1 - h) * (h + 1) * (1 - h) + (h + 1) * (1 - h) * (h + 1) =
      (2 : ℂ) • (1 - h * h) := by
    rw [two_smul]
    noncomm_ring
  have e : 1 - h * h =
      (1 / 2 : ℂ) • ((1 - h) * (h + 1) * (1 - h) + (h + 1) * (1 - h) * (h + 1)) := by
    rw [e2, smul_smul]
    norm_num
  rw [e]
  exact ((conj_pos hQ hP.isSelfAdjoint).add (conj_pos hP hQ.isSelfAdjoint)).smul_of_nonneg
    half_nonneg

lemma selfAdjoint_of {h : H →L[ℂ] H} (hP : (1 - h).IsPositive) : IsSelfAdjoint h := by
  have h2 : h = 1 - (1 - h) := by abel
  rw [h2]
  exact (IsSelfAdjoint.one (H →L[ℂ] H)).sub hP.isSelfAdjoint

lemma norm_le {h : H →L[ℂ] H} (hP : (1 - h).IsPositive) (hQ : (h + 1).IsPositive) (x : H) :
    ‖h x‖ ≤ ‖x‖ := by
  have hR := one_sub_sq_pos hP hQ
  have hsa := selfAdjoint_of hP
  have h1 := hR.re_inner_nonneg_left x
  have h3 : inner ℂ (h (h x)) x = inner ℂ (h x) (h x) := by
    have h4 := adjoint_inner_left h x (h x)
    rwa [hsa.adjoint_eq] at h4
  have h2 : RCLike.re (inner ℂ ((1 - h * h) x) x) = ‖x‖ ^ 2 - ‖h x‖ ^ 2 := by
    have e0 : (1 - h * h) x = x - h (h x) := rfl
    rw [e0, inner_sub_left, map_sub, h3, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  rw [h2] at h1
  by_contra hlt
  nlinarith [norm_nonneg (h x), norm_nonneg x]

lemma extreme_sub (M : VonNeumannAlgebra H) (h : H →L[ℂ] H)
    (hh : h ∈ Set.extremePoints ℝ (sac M)) : h ∈ involutions M := by
  obtain ⟨⟨hM, hl, hu⟩, hext⟩ := mem_extremePoints_iff_left.1 hh
  have hP : (1 - h).IsPositive := (le_def _ _).1 hu
  have hQ : (h + 1).IsPositive := by
    have h1 := (le_def _ _).1 hl
    rwa [sub_neg_eq_add] at h1
  have hsa := selfAdjoint_of hP
  have hR := (one_sub_sq_pos hP hQ).smul_of_nonneg half_nonneg
  have hcM : (1 / 2 : ℂ) • (1 - h * h) ∈ M :=
    show (1 / 2 : ℂ) • (1 - h * h) ∈ M.toStarSubalgebra from
      SMulMemClass.smul_mem _ (show 1 - h * h ∈ M.toStarSubalgebra from
        sub_mem (one_mem M) (mul_mem hM hM))
  have ha : h + (1 / 2 : ℂ) • (1 - h * h) ∈ sac M := by
    refine ⟨add_mem hM hcM, (le_def _ _).2 ?_, (le_def _ _).2 ?_⟩
    · have e : h + (1 / 2 : ℂ) • (1 - h * h) - -1 = (h + 1) + (1 / 2 : ℂ) • (1 - h * h) := by
        abel
      rw [e]
      exact hQ.add hR
    · have e1 : (1 - h) * (1 - h) = (2 : ℂ) • (1 - h) - (1 - h * h) := by
        rw [two_smul]
        noncomm_ring
      have e : 1 - (h + (1 / 2 : ℂ) • (1 - h * h)) = (1 / 2 : ℂ) • ((1 - h) * (1 - h)) := by
        rw [e1]
        module
      rw [e]
      exact (sq_pos hP.isSelfAdjoint).smul_of_nonneg half_nonneg
  have hb : h - (1 / 2 : ℂ) • (1 - h * h) ∈ sac M := by
    refine ⟨sub_mem hM hcM, (le_def _ _).2 ?_, (le_def _ _).2 ?_⟩
    · have e1 : (h + 1) * (h + 1) = (2 : ℂ) • (h + 1) - (1 - h * h) := by
        rw [two_smul]
        noncomm_ring
      have e : h - (1 / 2 : ℂ) • (1 - h * h) - -1 = (1 / 2 : ℂ) • ((h + 1) * (h + 1)) := by
        rw [e1]
        module
      rw [e]
      exact (sq_pos hQ.isSelfAdjoint).smul_of_nonneg half_nonneg
    · have e : 1 - (h - (1 / 2 : ℂ) • (1 - h * h)) = (1 - h) + (1 / 2 : ℂ) • (1 - h * h) := by
        abel
      rw [e]
      exact hP.add hR
  have hseg : h ∈ openSegment ℝ (h + (1 / 2 : ℂ) • (1 - h * h))
      (h - (1 / 2 : ℂ) • (1 - h * h)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have h0 := hext _ ha _ hb hseg
  have h1 : (1 / 2 : ℂ) • (1 - h * h) = 0 := by
    have h2 := congrArg (fun z => z - h) h0
    simpa using h2
  have h3 : 1 - h * h = 0 := by
    rcases smul_eq_zero.1 h1 with h4 | h4
    · norm_num at h4
    · exact h4
  exact ⟨hM, hsa.star_eq, (sub_eq_zero.1 h3).symm⟩

lemma inv_sub (M : VonNeumannAlgebra H) (τ : H →L[ℂ] H) (hτ : τ ∈ involutions M) :
    τ ∈ Set.extremePoints ℝ (sac M) := by
  obtain ⟨hM, hstar, hsq⟩ := hτ
  have hsa : IsSelfAdjoint τ := hstar
  have hP : (1 - τ).IsPositive := by
    have e1 : (1 - τ) * (1 - τ) = 1 - τ - τ + τ * τ := by noncomm_ring
    have e : 1 - τ = (1 / 2 : ℂ) • ((1 - τ) * (1 - τ)) := by
      rw [e1, hsq, show (1 : H →L[ℂ] H) - τ - τ + 1 = (2 : ℂ) • (1 - τ) by rw [two_smul]; abel,
        smul_smul]
      norm_num
    rw [e]
    exact (sq_pos ((IsSelfAdjoint.one (H →L[ℂ] H)).sub hsa)).smul_of_nonneg half_nonneg
  have hQ : (τ + 1).IsPositive := by
    have e1 : (τ + 1) * (τ + 1) = τ * τ + τ + τ + 1 := by noncomm_ring
    have e : τ + 1 = (1 / 2 : ℂ) • ((τ + 1) * (τ + 1)) := by
      rw [e1, hsq, show (1 : H →L[ℂ] H) + τ + τ + 1 = (2 : ℂ) • (τ + 1) by rw [two_smul]; abel,
        smul_smul]
      norm_num
    rw [e]
    exact (sq_pos (hsa.add (IsSelfAdjoint.one (H →L[ℂ] H)))).smul_of_nonneg half_nonneg
  have hmem : τ ∈ sac M :=
    ⟨hM, (le_def _ _).2 (by rwa [sub_neg_eq_add]), (le_def _ _).2 hP⟩
  refine mem_extremePoints_iff_left.2 ⟨hmem, ?_⟩
  rintro a ⟨-, hal, hau⟩ b ⟨-, hbl, hbu⟩ ⟨s, t, hs, ht, hst, hcomb⟩
  have haP : (1 - a).IsPositive := (le_def _ _).1 hau
  have haQ : (a + 1).IsPositive := by
    have h1 := (le_def _ _).1 hal
    rwa [sub_neg_eq_add] at h1
  have hbP : (1 - b).IsPositive := (le_def _ _).1 hbu
  have hbQ : (b + 1).IsPositive := by
    have h1 := (le_def _ _).1 hbl
    rwa [sub_neg_eq_add] at h1
  apply ContinuousLinearMap.ext
  intro x
  have hax := norm_le haP haQ x
  have hbx := norm_le hbP hbQ x
  have hτx : ‖τ x‖ = ‖x‖ := by
    refine le_antisymm (norm_le hP hQ x) ?_
    have h1 := norm_le hP hQ (τ x)
    have h2 : τ (τ x) = x := congrArg (fun T : H →L[ℂ] H => T x) hsq
    rwa [h2] at h1
  have hw : s • a x + t • b x = τ x := by
    rw [← hcomb]
    simp
  have hA : RCLike.re (inner ℂ (a x) (τ x)) ≤ ‖x‖ ^ 2 := by
    calc RCLike.re (inner ℂ (a x) (τ x)) ≤ ‖a x‖ * ‖τ x‖ := re_inner_le_norm _ _
      _ ≤ ‖x‖ * ‖x‖ := by
        rw [hτx]
        exact mul_le_mul_of_nonneg_right hax (norm_nonneg x)
      _ = ‖x‖ ^ 2 := (sq _).symm
  have hB : RCLike.re (inner ℂ (b x) (τ x)) ≤ ‖x‖ ^ 2 := by
    calc RCLike.re (inner ℂ (b x) (τ x)) ≤ ‖b x‖ * ‖τ x‖ := re_inner_le_norm _ _
      _ ≤ ‖x‖ * ‖x‖ := by
        rw [hτx]
        exact mul_le_mul_of_nonneg_right hbx (norm_nonneg x)
      _ = ‖x‖ ^ 2 := (sq _).symm
  have hsum : s * RCLike.re (inner ℂ (a x) (τ x)) + t * RCLike.re (inner ℂ (b x) (τ x)) =
      ‖x‖ ^ 2 := by
    have h1 : RCLike.re (inner ℂ (s • a x + t • b x) (τ x)) = ‖x‖ ^ 2 := by
      rw [hw, inner_self_eq_norm_sq, hτx]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) s, RCLike.real_smul_eq_coe_smul (K := ℂ) t,
      inner_add_left, inner_smul_left, inner_smul_left] at h1
    simpa using h1
  have hAeq : RCLike.re (inner ℂ (a x) (τ x)) = ‖x‖ ^ 2 := by nlinarith
  have hfin : ‖a x - τ x‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hAeq, hτx]
    nlinarith [hax, norm_nonneg (a x), norm_nonneg x]
  have h0 : ‖a x - τ x‖ = 0 := by
    nlinarith [norm_nonneg (a x - τ x)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

end OMA.S_mo_407903.Proof

open OMA.S_mo_407903.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_407903.main := by
  intro H _ _ _ M
  ext h
  exact ⟨extreme_sub M h, inv_sub M h⟩

import OMAStatements.S_mo_196114
import Mathlib

namespace OMA.Aux196114

open OMA.S_mo_196114

lemma fd (p v : C4) : fderiv ℂ g p v =
    2 * p 0 * v 0 + 4 * p 1 ^ 3 * v 1 + 4 * p 2 ^ 3 * v 2 + 3 * p 3 ^ 2 * v 3 := by
  have h0 : HasFDerivAt (fun y : C4 => y 0)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0) p := hasFDerivAt_apply 0 p
  have h1 : HasFDerivAt (fun y : C4 => y 1)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1) p := hasFDerivAt_apply 1 p
  have h2 : HasFDerivAt (fun y : C4 => y 2)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 2) p := hasFDerivAt_apply 2 p
  have h3 : HasFDerivAt (fun y : C4 => y 3)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 3) p := hasFDerivAt_apply 3 p
  have h := (((h0.pow 2).add (h1.pow 4)).add (h2.pow 4)).add (h3.pow 3)
  have hg : HasFDerivAt g _ p := h
  rw [hg.fderiv]
  simp

lemma fd0 : fderiv ℂ g 0 = 0 := by
  ext v
  rw [fd]
  simp

lemma nosec (f : ℂ → C4) (hf : IsLocalHolSectionAtZero f) : False := by
  obtain ⟨han, hf0, hev⟩ := hf
  have hcomp : ∀ i : Fin 4, AnalyticAt ℂ (fun ζ => f ζ i) 0 := fun i =>
    (analyticAt_pi_iff (f := fun i ζ => f ζ i)).mp han i
  have hz : ∀ i : Fin 4, (fun ζ => f ζ i) 0 = 0 := fun i => by
    show f 0 i = 0
    rw [hf0]
    rfl
  have hord : ∀ i : Fin 4, 1 ≤ analyticOrderAt (fun ζ => f ζ i) 0 := fun i =>
    Order.one_le_iff_ne_zero.mpr (analyticOrderAt_ne_zero.mpr ⟨hcomp i, hz i⟩)
  have four : ∀ i : Fin 4, (4 : ℕ∞) ≤ analyticOrderAt ((fun ζ => f ζ i) ^ 4) 0 := fun i => by
    rw [analyticOrderAt_pow (hcomp i)]
    calc (4 : ℕ∞) = 4 • (1 : ℕ∞) := by simp
      _ ≤ 4 • analyticOrderAt (fun ζ => f ζ i) 0 := nsmul_le_nsmul_right (hord i) 4
  have h4 : (4 : ℕ∞) ≤ analyticOrderAt (-((fun ζ => f ζ 1) ^ 4 + (fun ζ => f ζ 2) ^ 4)) 0 := by
    rw [analyticOrderAt_neg]
    exact (le_min (four 1) (four 2)).trans le_analyticOrderAt_add
  have h3 : analyticOrderAt (-((id : ℂ → ℂ) ^ 3)) 0 = 3 := by
    rw [analyticOrderAt_neg, analyticOrderAt_pow analyticAt_id, analyticOrderAt_id]
    simp
  have hlt : analyticOrderAt (-((id : ℂ → ℂ) ^ 3)) 0 <
      analyticOrderAt (-((fun ζ => f ζ 1) ^ 4 + (fun ζ => f ζ 2) ^ 4)) 0 := by
    rw [h3]
    refine lt_of_lt_of_le ?_ h4
    exact_mod_cast (show (3 : ℕ) < 4 by norm_num)
  have hsum := analyticOrderAt_add_eq_left_of_lt hlt
  rw [h3] at hsum
  have hcongr : ((fun ζ => f ζ 0) ^ 2) =ᶠ[nhds 0]
      (-((id : ℂ → ℂ) ^ 3) + -((fun ζ => f ζ 1) ^ 4 + (fun ζ => f ζ 2) ^ 4)) := by
    filter_upwards [hev] with ζ hζ
    obtain ⟨hg, hh⟩ := hζ
    have hg' : f ζ 0 ^ 2 + f ζ 1 ^ 4 + f ζ 2 ^ 4 + f ζ 3 ^ 3 = 0 := hg
    have hh' : f ζ 3 = ζ := hh
    rw [hh'] at hg'
    show f ζ 0 ^ 2 = -(ζ ^ 3) + -(f ζ 1 ^ 4 + f ζ 2 ^ 4)
    linear_combination hg'
  have key := analyticOrderAt_congr hcongr
  rw [hsum, analyticOrderAt_pow (hcomp 0), two_nsmul] at key
  by_cases htop : analyticOrderAt (fun ζ => f ζ 0) 0 = ⊤
  · rw [htop] at key
    simp at key
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn] at key
    have key' : n + n = 3 := by exact_mod_cast key
    omega

end OMA.Aux196114

open OMA.Aux196114 OMA.S_mo_196114 in
theorem OMA.solution : type_of% @OMA.S_mo_196114.main := by
  refine ⟨by simp [g], fd0, ?_, ?_, ?_⟩
  · intro p _ hp
    have e0 := fd p ![1, 0, 0, 0]
    have e1 := fd p ![0, 1, 0, 0]
    have e2 := fd p ![0, 0, 1, 0]
    have e3 := fd p ![0, 0, 0, 1]
    rw [hp] at e0 e1 e2 e3
    simp at e0 e1 e2 e3
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  · intro t
    refine ⟨fun _ => t, ?_, rfl⟩
    show fderiv ℂ g 0 (fun _ => t) = 0
    rw [fd0]
    rfl
  · rintro ⟨f, hf⟩
    exact nosec f hf

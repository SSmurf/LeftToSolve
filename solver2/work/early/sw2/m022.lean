import Mathlib
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
set_option maxHeartbeats 40000

-- ANC S wpc-local-smoothing-conjecture
section

/-!
# Sogge’s local smoothing conjecture
Source: https://en.wikipedia.org/wiki/Local_smoothing_conjecture
Credit: @my-other-github-account (catalog adaptation).
Definitions adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6,
Lean ComparatorChallenges/LocalSmoothing.lean (Apache-2.0).
For finite p the inhomogeneous Sobolev space is the completion of Schwartz
functions in the Bessel potential norm. The uniform estimate on this dense
class gives the unique bounded extension into the complete spacetime Lp.
Negative time in the negative-phase integral gives the required positive phase.
-/
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace OMA.S_wpc_local_smoothing_conjecture

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def angularFourier {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x

def angularInverse {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ

def halfWaveIntegral {n : ℕ} (t : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    angularFourier f ξ)

def besselPotential {n : ℕ} (s : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • angularFourier f ξ)

def observationMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Icc 1 2))

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p →
      ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α →
      ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
        MemLp (besselPotential (α) f)
          (ENNReal.ofReal p) ∧
        MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
          (ENNReal.ofReal p) (observationMeasure n) ∧
        eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
          (ENNReal.ofReal p) (observationMeasure n) ≤
        ENNReal.ofReal C *
          eLpNorm (besselPotential (α) f)
            (ENNReal.ofReal p) volume := by
  sorry

end OMA.S_wpc_local_smoothing_conjecture


end

-- ANC R wpc-local-smoothing-conjecture.R1
section

/-! Quantitative estimate adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). Separate the integral measurability needed for Mathlib MemLp from the uniform Fourier estimate. -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1

def H1 : Prop :=
    ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p →
      ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α →
      ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
        eLpNorm (besselPotential α f) (ENNReal.ofReal p) volume < ⊤ ∧
        eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
          (ENNReal.ofReal p) (observationMeasure n) ≤
        ENNReal.ofReal C *
          eLpNorm (besselPotential (α) f)
            (ENNReal.ofReal p) volume

def H2 : Prop := ∀ (n : ℕ) (α : ℝ) (f : SchwartzMap (Space n) ℂ),
    Measurable (besselPotential α f) ∧
    Measurable (fun z : Space n × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
end OMA.R_wpc_local_smoothing_conjecture_R1
end

-- BEGIN wpc-local-smoothing-conjecture.R1.H1.R1
section
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1
def H1 : Prop := ∀ (n : ℕ), 2 ≤ n → ∀ (p α : ℝ), 2*(n:ℝ)/(n-1) ≤ p → ((n:ℝ)-1)*(1/2-1/p)-1/p < α →
  let b : ContDiffBump (0 : Space n) := ⟨8,16,by norm_num,by norm_num⟩
  let l : Space n → ℂ := fun ξ => (b ξ : ℝ)
  let W := fun (φ : Space n → ℂ) (h t : ℝ) (f : SchwartzMap (Space n) ℂ) => angularInverse (fun ξ => Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) * φ (h • ξ) * angularFourier f ξ)
  let P := ENNReal.ofReal p
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SchwartzMap (Space n) ℂ, eLpNorm (besselPotential α f) P volume < ⊤ ∧ eLpNorm (fun z : Space n × ℝ => W l 1 (-z.2) f z.1) P (observationMeasure n) ≤ .ofReal C * eLpNorm (besselPotential α f) P volume

def H2 : Prop := ∀ (n : ℕ), 2 ≤ n → ∀ (p α : ℝ), 2*(n:ℝ)/(n-1) ≤ p → ((n:ℝ)-1)*(1/2-1/p)-1/p < α →
  let b : ContDiffBump (0 : Space n) := ⟨8,16,by norm_num,by norm_num⟩
  let l : Space n → ℂ := fun ξ => (b ξ : ℝ)
  let a : Space n → ℂ := fun ξ => l ((1/2:ℝ) • ξ) - l ξ
  let W := fun (φ : Space n → ℂ) (h t : ℝ) (f : SchwartzMap (Space n) ℂ) => angularInverse (fun ξ => Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) * φ (h • ξ) * angularFourier f ξ)
  let P := ENNReal.ofReal p
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SchwartzMap (Space n) ℂ, (∑' j : ℕ, eLpNorm (fun z : Space n × ℝ => W a ((2:ℝ)⁻¹ ^ j) (-z.2) f z.1) P (observationMeasure n)) ≤ .ofReal C * eLpNorm (besselPotential α f) P volume

def H3 : Prop := ∀ (n : ℕ) (P : ℝ≥0∞), 1 ≤ P →
  let b : ContDiffBump (0 : Space n) := ⟨8,16,by norm_num,by norm_num⟩
  let l : Space n → ℂ := fun ξ => (b ξ : ℝ)
  let a : Space n → ℂ := fun ξ => l ((1/2:ℝ) • ξ) - l ξ
  let W := fun (φ : Space n → ℂ) (h t : ℝ) (f : SchwartzMap (Space n) ℂ) => angularInverse (fun ξ => Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) * φ (h • ξ) * angularFourier f ξ)
  ∀ f : SchwartzMap (Space n) ℂ, eLpNorm (fun z : Space n × ℝ => halfWaveIntegral (-z.2) f z.1) P (observationMeasure n) ≤ eLpNorm (fun z : Space n × ℝ => W l 1 (-z.2) f z.1) P (observationMeasure n) + ∑' j : ℕ, eLpNorm (fun z : Space n × ℝ => W a ((2:ℝ)⁻¹ ^ j) (-z.2) f z.1) P (observationMeasure n)
end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1
end
-- STEP wpc-local-smoothing-conjecture.R1.H1.R1.H1
example : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1.H1 := by
  unfold OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-local-smoothing-conjecture.R1.H1.R1.H1
-- STEP wpc-local-smoothing-conjecture.R1.H1.R1.H3
example : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1.H3 := by
  unfold OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-local-smoothing-conjecture.R1.H1.R1.H3
-- END wpc-local-smoothing-conjecture.R1.H1.R1

-- BEGIN wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1
section
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1
def H1 : Prop := ∀ (n : ℕ), 2 ≤ n → ∀ p : ℝ, 2*(n:ℝ)/(n-1) ≤ p →
  let b : ContDiffBump (0 : Space n) := ⟨8,16,by norm_num,by norm_num⟩
  let l : Space n → ℂ := fun ξ => (b ξ : ℝ)
  let a : Space n → ℂ := fun ξ => l ((1/2:ℝ) • ξ) - l ξ
  let W := fun (φ : Space n → ℂ) (h t : ℝ) (f : SchwartzMap (Space n) ℂ) => angularInverse (fun ξ => Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) * φ (h • ξ) * angularFourier f ξ)
  let P := ENNReal.ofReal p
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ, eLpNorm (fun z : Space n × ℝ => W a h (-z.2) f z.1) P (observationMeasure n) ≤ .ofReal (C*h^(-(((n:ℝ)-1)*(1/2-1/p)-1/p))*(1+Real.log (1/h))^(2*n+5)) * eLpNorm f P volume

def H2 : Prop := ∀ (n : ℕ) (α : ℝ) (P : ℝ≥0∞), 1 ≤ P → P ≠ ⊤ →
  let b : ContDiffBump (0 : Space n) := ⟨8,16,by norm_num,by norm_num⟩
  let l : Space n → ℂ := fun ξ => (b ξ : ℝ)
  let a : Space n → ℂ := fun ξ => l ((1/2:ℝ) • ξ) - l ξ
  let W := fun (φ : Space n → ℂ) (h t : ℝ) (f : SchwartzMap (Space n) ℂ) => angularInverse (fun ξ => Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) * φ (h • ξ) * angularFourier f ξ)
  let d := fun j : ℕ => ((2:ℝ)⁻¹ ^ j)
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℕ) (f : SchwartzMap (Space n) ℂ), ∃ g : SchwartzMap (Space n) ℂ, (∀ t x, W a (d j) t g x = W a (d j) t f x) ∧ eLpNorm g P volume ≤ .ofReal (B * d j ^ α) * eLpNorm (besselPotential α f) P volume

def H3 : Prop := ∀ (A : ℕ) (ε : ℝ), 0 < ε →
  let d := fun j : ℕ => ((2:ℝ)⁻¹ ^ j)
  Summable (fun j => d j ^ ε * (1+Real.log (1/d j))^A)
end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1
end
-- STEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H2
example : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H2
-- STEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H3
example : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1.H3 := by
  unfold OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H3
-- END wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1

-- BEGIN wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1
section
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture
open scoped ComplexConjugate ContDiff ENNReal RealInnerProductSpace
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1
theorem angularFourier_conj {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    angularFourier (fun x ↦ conj (f x)) ξ = conj (angularFourier f (-ξ)) := by
  unfold angularFourier
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [← Complex.exp_conj]

theorem angularInverse_conj {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    angularInverse (fun ξ ↦ conj (g ξ)) x = conj (angularInverse g (-x)) := by
  unfold angularInverse
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp [← Complex.exp_conj]

theorem angularInverse_neg {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    angularInverse (fun ξ ↦ g (-ξ)) x = angularInverse g (-x) := by
  unfold angularInverse
  congr 1
  have h := integral_neg_eq_self (fun ξ : Space n ↦
    Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g (-ξ)) volume
  simpa only [neg_neg, inner_neg_right, inner_neg_left] using h.symm

theorem frequencyHalfWave_conj {n : ℕ} (φ f : Space n → ℂ) (h t : ℝ) (x : Space n) :
    let W := fun (φ : Space n → ℂ) (h t : ℝ) (f : Space n → ℂ) => angularInverse (fun ξ => Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) * φ (h • ξ) * angularFourier f ξ)
    W (fun ξ => conj (φ (-ξ))) h t (fun y => conj (f y)) x =
      conj (W φ h (-t) f x) := by
  dsimp only
  let g : Space n → ℂ := fun ξ => Complex.exp (-Complex.I * ((-t) * ‖ξ‖ : ℝ)) *
    φ (h • ξ) * angularFourier f ξ
  have he : (fun ξ => Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
      conj (φ (-(h • ξ))) * angularFourier (fun y => conj (f y)) ξ) =
      (fun ξ => conj (g (-ξ))) := by
    funext ξ
    rw [angularFourier_conj]
    simp [g, ← Complex.exp_conj, smul_neg]
  rw [he, angularInverse_conj,
    angularInverse_neg, neg_neg]


def H1 : Prop := (∀ (n : ℕ), 2 ≤ n → ∀ φ : Space n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
    let W := fun (φ : Space n → ℂ) (h t : ℝ) (f : Space n → ℂ) => angularInverse (fun ξ => Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) * φ (h • ξ) * angularFourier f ξ)
    let q := ENNReal.ofReal (2*(n:ℝ)/(n-1))
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ, MemLp (fun z : Space n × ℝ => W φ h z.2 f z.1) q (observationMeasure n) ∧ eLpNorm (fun z : Space n × ℝ => W φ h z.2 f z.1) q (observationMeasure n) ≤ .ofReal (C*(1+Real.log (1/h))^(2*n+5)) * eLpNorm f q volume) →
  ∀ (n : ℕ), 2 ≤ n → ∀ p : ℝ, 2*(n:ℝ)/(n-1) ≤ p →
  let b : ContDiffBump (0 : Space n) := ⟨8,16,by norm_num,by norm_num⟩
  let l : Space n → ℂ := fun ξ => (b ξ : ℝ)
  let a : Space n → ℂ := fun ξ => l ((1/2:ℝ) • ξ) - l ξ
  let W := fun (φ : Space n → ℂ) (h t : ℝ) (f : SchwartzMap (Space n) ℂ) => angularInverse (fun ξ => Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) * φ (h • ξ) * angularFourier f ξ)
  let P := ENNReal.ofReal p
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ, eLpNorm (fun z : Space n × ℝ => W a h z.2 f z.1) P (observationMeasure n) ≤ .ofReal (C*h^(-(((n:ℝ)-1)*(1/2-1/p)-1/p))*(1+Real.log (1/h))^(2*n+5)) * eLpNorm f P volume

def H2 : Prop := ∀ (n : ℕ), 2 ≤ n → ∀ φ : Space n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
    let W := fun (φ : Space n → ℂ) (h t : ℝ) (f : Space n → ℂ) => angularInverse (fun ξ => Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) * φ (h • ξ) * angularFourier f ξ)
    let q := ENNReal.ofReal (2*(n:ℝ)/(n-1))
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ, MemLp (fun z : Space n × ℝ => W φ h z.2 f z.1) q (observationMeasure n) ∧ eLpNorm (fun z : Space n × ℝ => W φ h z.2 f z.1) q (observationMeasure n) ≤ .ofReal (C*(1+Real.log (1/h))^(2*n+5)) * eLpNorm f q volume
end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1
end
-- STEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H1
example : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H1
-- END wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1

-- BEGIN wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1
section
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0),
   WavePackets/{Periodic,Euclidean,Logarithmic,AllScales}. -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture
open scoped ContDiff ENNReal
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

def H1 : Prop := ∀ (n : ℕ), 2 ≤ n → ∀ φ : Space n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
  let p := ENNReal.ofReal (2*(n:ℝ)/(n-1))
  let freq := fun (k : Fin n → ℤ) => (2 * Real.pi / 100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n)
  let periodicW := fun (h t : ℝ) (g : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) => ∑' k : Fin n → ℤ, Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * φ (h • freq k) * UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x
  let torusBound := fun (h : ℝ) (A : ℝ≥0∞) => ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
    eLpNorm (fun z : ℝ × UnitAddTorus (Fin n) => periodicW h z.1 g z.2) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤ A * eLpNorm g p volume
  let euclideanW := fun (h : ℝ) (f : SchwartzMap (Space n) ℂ) (z : Space n × ℝ) => angularInverse (fun ξ => Complex.exp (-Complex.I * (z.2 * ‖ξ‖ : ℝ)) * φ (h • ξ) * angularFourier f ξ) z.1
  ∃ K D : ℝ, 0 ≤ K ∧ 0 ≤ D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ A : ℝ, 0 ≤ A → torusBound h (.ofReal A) →
    ∀ f : SchwartzMap (Space n) ℂ, MemLp (euclideanW h f) p (observationMeasure n) ∧
      eLpNorm (euclideanW h f) p (observationMeasure n) ≤ .ofReal (K*A+D) * eLpNorm f p volume

def H2 : Prop := ∀ (n : ℕ), 2 ≤ n → ∀ φ : Space n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
  let p := ENNReal.ofReal (2*(n:ℝ)/(n-1))
  let freq := fun (k : Fin n → ℤ) => (2 * Real.pi / 100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n)
  let periodicW := fun (h t : ℝ) (g : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) => ∑' k : Fin n → ℤ, Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * φ (h • freq k) * UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x
  let torusBound := fun (h : ℝ) (A : ℝ≥0∞) => ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
    eLpNorm (fun z : ℝ × UnitAddTorus (Fin n) => periodicW h z.1 g z.2) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤ A * eLpNorm g p volume
  ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → torusBound h (.ofReal (C*(1+Real.log (1/h))^(2*n+5)))
end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1
end
-- STEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1
example : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1
-- END wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1

-- BEGIN wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1
section
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0),
   WavePackets/{AllScales,Homogeneity,Bernstein,NormalizedCritical}. -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture
open scoped ContDiff ENNReal
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Normalized small-scale periodic critical estimate (source:
`normalized_periodic_critical_of_packet_solvability`). -/
def H1 : Prop := ∀ (n : ℕ), 2 ≤ n → ∀ φ : Space n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
  let p := ENNReal.ofReal (2*(n:ℝ)/(n-1))
  let freq := fun (k : Fin n → ℤ) => (2 * Real.pi / 100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n)
  let periodicW := fun (h t : ℝ) (g : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) => ∑' k : Fin n → ℤ, Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * φ (h • freq k) * UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x
  ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g → eLpNorm g p volume ≤ 1 →
      eLpNorm (fun z : ℝ × UnitAddTorus (Fin n) => periodicW h z.1 g z.2) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        .ofReal (C*(1+Real.log (1/h))^(2*n+5))

/-- Coarse Bernstein bound (source: `periodic_coarse_bernstein`). -/
def H2 : Prop := ∀ (n : ℕ), ∀ φ : Space n → ℂ, Continuous φ → HasCompactSupport φ →
  let freq := fun (k : Fin n → ℤ) => (2 * Real.pi / 100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n)
  let periodicW := fun (h t : ℝ) (g : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) => ∑' k : Fin n → ℤ, Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * φ (h • freq k) * UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x
  ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ g : UnitAddTorus (Fin n) → ℂ, ∀ t x,
    ‖periodicW h t g x‖ ≤ C * (h⁻¹) ^ n * ∫ y, ‖g y‖
end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
end
-- STEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2
example : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2
-- END wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1

-- ANC R wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1
section
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0),
   WavePackets/{NormalizedCritical,AngularPartition,Preprojection,RestrictedSector,
   SectorFromPDE,LogarithmicFactors,SectorScale}. The four hypotheses are the source
   theorems `uniform_angular_partition`, `uniform_preprojection`,
   `periodic_bound_of_restricted_sectors` and the sector bound
   `periodic_sector_bound_of_packet_solvability` composed with `positive_packet_solvability`,
   with source definitions inlined. -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture
open scoped ContDiff ENNReal FourierTransform
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Uniform angular partition (source `uniform_angular_partition`, `d = n + 1`). -/
def H1 : Prop := ∀ (n : ℕ) (φ : Space (n + 2) → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
  let gK := fun η : EuclideanSpace ℝ (Option (Fin (n + 1))) => (η none + ‖η‖) / Real.sqrt 2
  let gV := fun η : EuclideanSpace ℝ (Option (Fin (n + 1))) => (gK η)⁻¹ • (WithLp.toLp 2 (fun i => ((η (some i) : ℝ) : ℂ)) : EuclideanSpace ℂ (Fin (n + 1)))
  let iso := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n + 1)).symm
  ∃ Cc Ck γ₀ : ℝ, ∃ K : Set (EuclideanSpace ℝ (Option (Fin (n + 1)))),
    0 < Cc ∧ 0 ≤ Ck ∧ 0 < γ₀ ∧ IsCompact K ∧ (∀ η ∈ K, 0 < gK η) ∧ (∀ η ∈ K, ‖gV η‖ ≤ 1 / 40) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ (I : Type) (_ : Fintype I) (ψ : I → Space (n + 2) → ℂ) (R : I → Space (n + 2) ≃ₗᵢ[ℝ] Space (n + 2)),
        (Fintype.card I : ℝ) ≤ Cc * (γ⁻¹) ^ (n + 1) ∧ (fun ξ => ∑ i : I, ψ i ξ) = φ ∧
        ∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ tsupport φ ∧
          eLpNorm (𝓕⁻ (ψ i)) 1 volume ≤ ENNReal.ofReal Ck ∧
          ∀ ξ ∈ tsupport (ψ i), iso.symm (R i ξ) ∈ K ∧ ‖gV (iso.symm (R i ξ))‖ ≤ 4 * ((n + 1 : ℕ) : ℝ) * γ

/-- Uniform preprojection with logarithmic amplitude count (source `uniform_preprojection`). -/
def H2 : Prop := ∀ (n : ℕ) (φ : Space n → ℂ), HasCompactSupport φ → 0 ∉ tsupport φ →
  let freq := fun (k : Fin n → ℤ) => (2 * Real.pi / 100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n)
  let W := fun (χ : Space n → ℂ) (h t : ℝ) (g : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) => ∑' k : Fin n → ℤ, Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * χ (h • freq k) * UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x
  ∃ (ψ : Space n → ℂ) (B D : ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 ∉ tsupport ψ ∧
    (∀ ξ ∈ tsupport φ, ψ ξ = 1) ∧ 1 ≤ B ∧ 0 < D ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → ∀ f : UnitAddTorus (Fin n) → ℂ, Measurable f → Integrable f → eLpNorm f p volume ≤ 1 →
        eLpNorm (W ψ h 0 f) p volume ≤ ENNReal.ofReal B ∧ (∀ x, ‖W ψ h 0 f x‖ < (2 : ℝ) ^ N) ∧
        ∀ t, W φ h t (W ψ h 0 f) = W φ h t f

/-- Assembly of restricted sector estimates (source `periodic_bound_of_restricted_sectors`). -/
def H3 : Prop := ∀ (n : ℕ) {ι : Type} (s : Finset ι) (φ : ι → Space n → ℂ),
  let freq := fun (k : Fin n → ℤ) => (2 * Real.pi / 100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n)
  let W := fun (χ : Space n → ℂ) (h t : ℝ) (g : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) => ∑' k : Fin n → ℤ, Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * χ (h • freq k) * UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x
  (∀ i ∈ s, HasCompactSupport (φ i)) → (∀ i ∈ s, ContDiff ℝ ∞ (φ i)) → (∀ i ∈ s, (0 : Space n) ∉ tsupport (φ i)) →
  ∀ {h : ℝ}, 0 < h → ∀ {f : UnitAddTorus (Fin n) → ℂ}, Measurable f → ∀ (N : ℕ), (∀ x, ‖f x‖ < (2 : ℝ) ^ N) →
  ∀ {p : ℝ}, 2 ≤ p → ∀ {R K : ℝ≥0∞} {μ : Measure (ℝ × UnitAddTorus (Fin n))},
  (∀ i ∈ s, eLpNorm (𝓕⁻ (φ i)) 1 volume ≤ K) →
  (∀ i ∈ s, ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g →
    (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => W (φ i) h q.1 g q.2) (.ofReal p) μ) ^ p ≤
      R * ((eLpNorm (W (φ i) h 0 g) ⊤ volume) ^ (p - 2) * (eLpNorm (W (φ i) h 0 g) 2 volume) ^ (2 : ℝ))) →
  eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => W (∑ i ∈ s, φ i) h q.1 f q.2) (.ofReal p) μ ≤
    (s.card : ℝ≥0∞) * (N + 1 : ℝ≥0∞) * ((R * K ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) * max 1 (eLpNorm f (.ofReal p) volume))

/-- Logarithmic restricted sector estimate (source `periodic_sector_bound_of_packet_solvability`
with `positive_packet_solvability`). -/
def H4 : Prop := ∀ (n : ℕ) {K : Set (EuclideanSpace ℝ (Option (Fin (n + 1))))},
  let freq := fun (k : Fin (n + 2) → ℤ) => (2 * Real.pi / 100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : Space (n + 2))
  let W := fun (χ : Space (n + 2) → ℂ) (h t : ℝ) (g : UnitAddTorus (Fin (n + 2)) → ℂ) (x : UnitAddTorus (Fin (n + 2))) => ∑' k : Fin (n + 2) → ℤ, Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * χ (h • freq k) * UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x
  let gK := fun η : EuclideanSpace ℝ (Option (Fin (n + 1))) => (η none + ‖η‖) / Real.sqrt 2
  let gV := fun η : EuclideanSpace ℝ (Option (Fin (n + 1))) => (gK η)⁻¹ • (WithLp.toLp 2 (fun i => ((η (some i) : ℝ) : ℂ)) : EuclideanSpace ℂ (Fin (n + 1)))
  let iso := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n + 1)).symm
  IsCompact K → (∀ η ∈ K, 0 < gK η) → (∀ η ∈ K, ‖gV η‖ ≤ 1 / 40) → ∀ {A : ℝ}, 0 ≤ A →
  ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∀ (R : Space (n + 2) ≃ₗᵢ[ℝ] Space (n + 2)) (φ : Space (n + 2) → ℂ), HasCompactSupport φ →
      (∀ ξ ∈ tsupport φ, iso.symm (R ξ) ∈ K) → (∀ ξ ∈ tsupport φ, Real.sqrt (D * (1 + Real.log h⁻¹)) * ‖gV (iso.symm (R ξ))‖ ≤ A) →
      ∀ g : UnitAddTorus (Fin (n + 2)) → ℂ, let p : ℝ := 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => W φ h q.1 g q.2) (.ofReal p) ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ^ p ≤
          ENNReal.ofReal (C * (1 + Real.log h⁻¹) ^ (p * (3 * ((n : ℝ) + 5) / 2))) *
            (eLpNorm (W φ h 0 g) ⊤ volume ^ (p - 2) * eLpNorm (W φ h 0 g) 2 volume ^ (2 : ℝ))

theorem root_log_factor {c k p α x : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (hp : 2 ≤ p) (hx : 0 < x) :
    (ENNReal.ofReal (c * x ^ (p * α)) * ENNReal.ofReal k ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) =
    ENNReal.ofReal ((c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * x ^ α) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have hreal : ((c * x ^ (p * α)) * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) =
      (c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * x ^ α := by
    rw [show c * x ^ (p * α) * k ^ p * (2 : ℝ) ^ (p - 2) = (c * k ^ p * (2 : ℝ) ^ (p - 2)) * x ^ (p * α) by ring]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le]
    congr 1; congr 1; field_simp
  rw [ENNReal.ofReal_rpow_of_nonneg hk hp0.le, show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp0).le, hreal]

theorem width_count (d : ℕ) {γ₀ L : ℝ} (hL : 0 < L) :
    ((γ₀ / Real.sqrt L)⁻¹) ^ d = (γ₀⁻¹) ^ d * L ^ ((d : ℝ) / 2) := by
  rw [inv_div, div_eq_mul_inv, mul_pow, mul_comm]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  congr 1; ring

theorem assembled_log_factor (d : ℕ) {a b c k B D γ₀ p x : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 ≤ k) (_ : 0 ≤ B)
    (hD : 0 < D) (hγ₀ : 0 < γ₀) (hp : 2 ≤ p) (hx : 0 < x) :
    ENNReal.ofReal (a * (γ₀ / Real.sqrt (D * x))⁻¹ ^ d) * ENNReal.ofReal (b * x) *
      ((ENNReal.ofReal (c * x ^ (p * (3 * ((d : ℝ) + 4) / 2))) *
        ENNReal.ofReal k ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) * ENNReal.ofReal B) =
      ENNReal.ofReal ((a * (γ₀⁻¹) ^ d * D ^ ((d : ℝ) / 2) * b *
          (c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * B) * x ^ (2 * d + 7)) := by
  rw [root_log_factor hc hk hp hx, width_count d (mul_pos hD hx), Real.mul_rpow hD.le hx.le]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hexp : (d : ℝ) / 2 + 1 + 3 * ((d : ℝ) + 4) / 2 = (2 * d + 7 : ℕ) := by push_cast; ring
  rw [← Real.rpow_natCast x (2 * d + 7), ← hexp, Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
  ring
end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
end

-- BEGIN wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1
section
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0):
   Cylinder/Estimate, LocalEnergyCylinder, Packet/RestrictedBound and SectorFromPDE.
   The PDE witness is the corrected packet energy on the three-dimensional cylinder. -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture Laplacian Real Set
open scoped ContDiff ENNReal FourierTransform
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def H1 : Prop := ∃ M : ℝ, 0 < M ∧ ∀ a : ℝ, 0 < a → 4*a ≤ 1 →
  let rad := fun x : Space 3 => √((x 1)^2+(x 2)^2)
  let U := {x | a < rad x ∧ rad x < 4}
  let z := fun t r θ : ℝ => (WithLp.toLp 2 ![t,r*cos θ,r*sin θ] : Space 3)
  ∀ F : Space 3 → ℝ, (ContDiffOn ℝ ∞ F U ∧ (∀ x ∈ U, 0 ≤ F x ∧ Δ F x ≤ 0)) → (∫ t in (1:ℝ)..2, ∫ θ in (0:ℝ)..(2*π), F (z t (2*a) θ)) ≤ M * ((1+|log (2*a)|)^3 * F (z 0 (4*a) 0))

def H2 : Prop := ∀ (n : ℕ), let V := EuclideanSpace ℝ (Option (Fin (n+1)))
  let k := fun y : V => (y none + ‖y‖)/√2
  let v := fun y : V => (k y)⁻¹ • (WithLp.toLp 2 (fun i => ((y (some i):ℝ):ℂ)) : EuclideanSpace ℂ (Fin (n+1)))
  ∀ K : Set V, IsCompact K → (∀ y ∈ K, 0 < k y) → (∀ y ∈ K, ‖v y‖ ≤ 1/40) → ∀ A : ℝ, 0 ≤ A →
  ∃ C D b : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < b ∧ b ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ b →
  let J := Fin (n+2) → ℤ
  let ξ := fun j : J => (2*π/100) • (WithLp.toLp 2 (fun i => (j i : ℝ)) : Space (n+2))
  ∀ (R : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (s : Finset J) (c : J → ℂ),
  let y := fun j => (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n+1)).symm).symm (R (h • ξ j))
  let l := 1+log h⁻¹
  (∀ j ∈ s, y j ∈ K ∧ √(D*l)*‖v (y j)‖ ≤ A) →
  let W := fun (t : ℝ) (x : UnitAddTorus (Fin (n+2))) => ∑ j ∈ s, Complex.exp (-Complex.I * ((t*‖ξ j‖:ℝ):ℂ)) * c j * UnitAddTorus.mFourier j x
  let p := 2*(((n:ℝ)+2)/(n+1))
  let a := h*(D*l)
  0 < a ∧ 4*a ≤ 1 ∧
  let rad := fun x : Space 3 => √((x 1)^2+(x 2)^2)
  let U := {x | a < rad x ∧ rad x < 4}
  let z := fun t r θ : ℝ => (WithLp.toLp 2 ![t,r*cos θ,r*sin θ] : Space 3)
  ∃ F : Space 3 → ℝ, (ContDiffOn ℝ ∞ F U ∧ (∀ x ∈ U, 0 ≤ F x ∧ Δ F x ≤ 0)) ∧
  eLpNorm (fun q : ℝ × _ => W q.1 q.2) (.ofReal p) ((volume.restrict (Icc (1:ℝ) 2)).prod volume)^p ≤ ENNReal.ofReal (∫ t in (1:ℝ)..2, ∫ θ in (0:ℝ)..(2*π), F (z t (2*a) θ)) ∧
  ENNReal.ofReal ((1+|log (2*a)|)^3 * F (z 0 (4*a) 0)) ≤ ENNReal.ofReal (C*l^(p*(3*((n:ℝ)+5)/2))) * (eLpNorm (W 0) ⊤ volume^(p-2)*eLpNorm (W 0) 2 volume^(2:ℝ))

def H3 : Prop := ∀ (n : ℕ) (φ : Space (n+2) → ℂ) (h : ℝ), HasCompactSupport φ → 0 < h →
  let ξ := fun (j : Fin (n+2) → ℤ) => (2*π/100) • (WithLp.toLp 2 (fun i => (j i : ℝ)) : Space (n+2))
  ∃ s : Finset (Fin (n+2) → ℤ), ∀ j, j ∈ s ↔ φ (h • ξ j) ≠ 0
end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
end
-- STEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1
example : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  unfold OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1
-- STEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3
example : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  unfold OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3
-- END wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1

-- BEGIN wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2
section
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0):
   Cylinder/Estimate, LocalEnergyCylinder, Packet/RestrictedBound and SectorFromPDE.
   The PDE witness is the corrected packet energy on the three-dimensional cylinder. -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture Laplacian Real Set
open scoped ContDiff ENNReal FourierTransform
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def H1 : Prop := ∀ (U : Set (Space 3)) (f : Space 3 → ℝ) (δ : ℝ)
    (γ : ℝ × ℝ → Space 3) (x₀ : Space 3) (q : ℝ → ℝ) (M : ℝ),
    Continuous γ → (∀ p, γ p ∈ U) → Continuous q →
    (∀ t ∈ Icc (1:ℝ) 2, ∀ θ, q t ≤ f (γ (t,θ))) → f x₀ ≤ M →
    (∃ F : Space 3 → ℝ, ContDiffOn ℝ ∞ F U ∧ (∀ x ∈ U, 0 ≤ F x ∧ Δ F x ≤ 0) ∧
      (∀ x ∈ U, f x ≤ F x) ∧ ∀ x, F x ≤ f x + 4*δ) →
    ∃ F : Space 3 → ℝ, (ContDiffOn ℝ ∞ F U ∧ (∀ x ∈ U, 0 ≤ F x ∧ Δ F x ≤ 0)) ∧
      (2*π)*(∫ t in (1:ℝ)..2, q t) ≤ (∫ t in (1:ℝ)..2, ∫ θ in (0:ℝ)..(2*π), F (γ (t,θ))) ∧ F x₀ ≤ M+4*δ

def H2 : Prop := ∀ (n : ℕ), let V := EuclideanSpace ℝ (Option (Fin (n+1)))
  let k := fun y : V => (y none + ‖y‖)/√2
  let v := fun y : V => (k y)⁻¹ • (WithLp.toLp 2 (fun i => ((y (some i):ℝ):ℂ)) : EuclideanSpace ℂ (Fin (n+1)))
  ∀ K : Set V, IsCompact K → (∀ y ∈ K, 0 < k y) → (∀ y ∈ K, ‖v y‖ ≤ 1/40) → ∀ A : ℝ, 0 ≤ A →
  ∃ C D b : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < b ∧ b ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ b →
  let J := Fin (n+2) → ℤ
  let ξ := fun j : J => (2*π/100) • (WithLp.toLp 2 (fun i => (j i : ℝ)) : Space (n+2))
  ∀ (R : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (s : Finset J) (c : J → ℂ),
  let y := fun j => (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n+1)).symm).symm (R (h • ξ j))
  let l := 1+log h⁻¹
  (∀ j ∈ s, y j ∈ K ∧ √(D*l)*‖v (y j)‖ ≤ A) →
  let W := fun (t : ℝ) (x : UnitAddTorus (Fin (n+2))) => ∑ j ∈ s, Complex.exp (-Complex.I * ((t*‖ξ j‖:ℝ):ℂ)) * c j * UnitAddTorus.mFourier j x
  let p := 2*(((n:ℝ)+2)/(n+1))
  let a := h*(D*l)
  0 < a ∧ 4*a ≤ 1 ∧
  let rad := fun x : Space 3 => √((x 1)^2+(x 2)^2)
  let U := {x | a < rad x ∧ rad x < 4}
  let z := fun t r θ : ℝ => (WithLp.toLp 2 ![t,r*cos θ,r*sin θ] : Space 3)
  let γ := fun p : ℝ × ℝ => z p.1 (2*a) p.2
  ∃ (f : Space 3 → ℝ) (δ M : ℝ) (q : ℝ → ℝ), Continuous q ∧
    (∀ t ∈ Icc (1:ℝ) 2, ∀ θ, q t ≤ f (γ (t,θ))) ∧ f (z 0 (4*a) 0) ≤ M ∧
    (∃ F : Space 3 → ℝ, ContDiffOn ℝ ∞ F U ∧ (∀ x ∈ U, 0 ≤ F x ∧ Δ F x ≤ 0) ∧
      (∀ x ∈ U, f x ≤ F x) ∧ ∀ x, F x ≤ f x + 4*δ) ∧
    eLpNorm (fun q : ℝ × _ => W q.1 q.2) (.ofReal p) ((volume.restrict (Icc (1:ℝ) 2)).prod volume)^p ≤ ENNReal.ofReal ((2*π)*(∫ t in (1:ℝ)..2, q t)) ∧
    ENNReal.ofReal ((1+|log (2*a)|)^3 * (M+4*δ)) ≤ ENNReal.ofReal (C*l^(p*(3*((n:ℝ)+5)/2))) * (eLpNorm (W 0) ⊤ volume^(p-2)*eLpNorm (W 0) 2 volume^(2:ℝ))
end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2
end
-- STEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2.H1
example : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2.H1 := by
  unfold OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2.H1
-- END wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2

-- BEGIN wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2.H2.R1
section
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0):
   Cylinder/Estimate, LocalEnergyCylinder, Packet/RestrictedBound and SectorFromPDE.
   The PDE witness is the corrected packet energy on the three-dimensional cylinder. -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture Laplacian Real Set
open scoped ContDiff ENNReal FourierTransform
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def H1 : Prop := ∀ (n : ℕ) (s : Finset (Fin (n+2) → ℤ)) (c : (Fin (n+2) → ℤ) → ℂ),
  let ξ := fun (j : Fin (n+2) → ℤ) => (2*π/100) • (WithLp.toLp 2 (fun i => (j i : ℝ)) : Space (n+2))
  let W := fun (c : (Fin (n+2) → ℤ) → ℂ) (t : ℝ) (x : UnitAddTorus (Fin (n+2))) => ∑ j ∈ s, Complex.exp (-Complex.I * ((t*‖ξ j‖:ℝ):ℂ)) * c j * UnitAddTorus.mFourier j x
  let p := 2*(((n:ℝ)+2)/(n+1))
  let out := fun c => eLpNorm (fun q : ℝ × _ => W c q.1 q.2) (.ofReal p) ((volume.restrict (Icc (1:ℝ) 2)).prod volume)^p
  let inp := fun c => eLpNorm (W c 0) ⊤ volume^(p-2)*eLpNorm (W c 0) 2 volume^(2:ℝ)
  out c = 0 ∨ ∃ c' Z, 0 < Z ∧ eLpNorm (W c' 0) ⊤ volume = 1 ∧ out c = ENNReal.ofReal Z * out c' ∧ ENNReal.ofReal Z * inp c' = inp c

def H2 : Prop := ∀ (n : ℕ), let V := EuclideanSpace ℝ (Option (Fin (n+1)))
  let k := fun y : V => (y none + ‖y‖)/√2
  let v := fun y : V => (k y)⁻¹ • (WithLp.toLp 2 (fun i => ((y (some i):ℝ):ℂ)) : EuclideanSpace ℂ (Fin (n+1)))
  ∀ K : Set V, IsCompact K → (∀ y ∈ K, 0 < k y) → (∀ y ∈ K, ‖v y‖ ≤ 1/40) → ∀ A : ℝ, 0 ≤ A →
  ∃ C D b : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < b ∧ b ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ b →
  let J := Fin (n+2) → ℤ
  let ξ := fun j : J => (2*π/100) • (WithLp.toLp 2 (fun i => (j i : ℝ)) : Space (n+2))
  ∀ (R : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (s : Finset J) (c : J → ℂ),
  let y := fun j => (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n+1)).symm).symm (R (h • ξ j))
  let l := 1+log h⁻¹
  (∀ j ∈ s, y j ∈ K ∧ √(D*l)*‖v (y j)‖ ≤ A) →
  let W := fun (t : ℝ) (x : UnitAddTorus (Fin (n+2))) => ∑ j ∈ s, Complex.exp (-Complex.I * ((t*‖ξ j‖:ℝ):ℂ)) * c j * UnitAddTorus.mFourier j x
  let p := 2*(((n:ℝ)+2)/(n+1))
  let a := h*(D*l)
  0 < a ∧ 4*a ≤ 1 ∧ (eLpNorm (W 0) ⊤ volume = 1 →
  let rad := fun x : Space 3 => √((x 1)^2+(x 2)^2)
  let U := {x | a < rad x ∧ rad x < 4}
  let z := fun t r θ : ℝ => (WithLp.toLp 2 ![t,r*cos θ,r*sin θ] : Space 3)
  let γ := fun p : ℝ × ℝ => z p.1 (2*a) p.2
  ∃ (f : Space 3 → ℝ) (δ M : ℝ) (q : ℝ → ℝ), Continuous q ∧
    (∀ t ∈ Icc (1:ℝ) 2, ∀ θ, q t ≤ f (γ (t,θ))) ∧ f (z 0 (4*a) 0) ≤ M ∧
    (∃ F : Space 3 → ℝ, ContDiffOn ℝ ∞ F U ∧ (∀ x ∈ U, 0 ≤ F x ∧ Δ F x ≤ 0) ∧
      (∀ x ∈ U, f x ≤ F x) ∧ ∀ x, F x ≤ f x + 4*δ) ∧
    eLpNorm (fun q : ℝ × _ => W q.1 q.2) (.ofReal p) ((volume.restrict (Icc (1:ℝ) 2)).prod volume)^p ≤ ENNReal.ofReal ((2*π)*(∫ t in (1:ℝ)..2, q t)) ∧
    ENNReal.ofReal ((1+|log (2*a)|)^3 * (M+4*δ)) ≤ ENNReal.ofReal (C*l^(p*(3*((n:ℝ)+5)/2))) * (eLpNorm (W 0) ⊤ volume^(p-2)*eLpNorm (W 0) 2 volume^(2:ℝ)))
end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1
end
-- STEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2.H2.R1.H1
example : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2.H2.R1.H1
-- END wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2.H2.R1

-- ANC S wpc-one-way-functions
section

namespace OMA.S_wpc_one_way_functions

/-- The inverter receives the unary input length, the function value, and its coin tape.
The separators are distinguished from both bit symbols. -/
def encodeInverterInput (input : ℕ × List Bool × List Bool) : List (Option Bool) :=
  List.replicate input.1 (some true) ++ [none] ++ input.2.1.map some ++ [none] ++
    input.2.2.map some

/-- Success probability over an independent uniform input and uniform coin tape.
Success means that the inverter returns any preimage of the supplied value. -/
noncomputable def inversionProbability (f : List Bool → List Bool)
    (invert : ℕ × List Bool × List Bool → List Bool) (n coins : ℕ) : ℚ := by
  classical
  let successful := Finset.univ.filter (fun sample : (Fin n → Bool) × (Fin coins → Bool) =>
    let y := f (List.ofFn sample.1)
    f (invert (n, y, List.ofFn sample.2)) = y)
  exact (successful.card : ℚ) / (2 : ℚ) ^ (n + coins)

/-- There exists a polynomial-time function on binary strings whose inversion
probability is negligible for every uniform probabilistic polynomial-time inverter. -/
theorem main :
    ∃ f : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
        ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
          Nonempty (Turing.TM2ComputableInPolyTime encodeInverterInput id invert) →
            ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧
              ∀ n : ℕ, N ≤ n →
                inversionProbability f invert n (coins.eval n) < 1 / (n : ℚ) ^ k := by
  sorry

end OMA.S_wpc_one_way_functions


end

-- BEGIN wpc-one-way-functions.R1
section


-- Reduction wpc-one-way-functions.R1 of Do one-way functions exist?
-- Credit: @tempico
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The witness is fixed concretely: squaring modulo the RSA-2048 factoring
challenge modulus, the famous public unfactored 617-digit challenge number
(verified against the archived RSA Laboratories challenge list and the
published RSA number tables).  A bitstring is decoded big-endian as a natural
number via x.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0, the square
is reduced modulo the modulus, and the result is re-encoded as its binary
digits (least significant first), mapped to Booleans.  The convention is total
and fixed.

H1 is the polynomial-time computability of this squaring map, and H2 is the
negligibility of the success probability of every uniform probabilistic
polynomial-time inverter.  Both are hypotheses: proving all of them closes
the problem.
-/

namespace OMA.R_wpc_one_way_functions_R1

open OMA.S_wpc_one_way_functions

/-- H1: squaring modulo the RSA-2048 challenge modulus is a polynomial-time
computable function on bitstrings. -/
def H1 : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id id
    (fun x : List Bool =>
      (Nat.digits 2
          ((x.foldl (fun (acc : ℕ) (b : Bool) =>
              2 * acc + (if b then (1 : ℕ) else 0)) 0 *
            x.foldl (fun (acc : ℕ) (b : Bool) =>
              2 * acc + (if b then (1 : ℕ) else 0)) 0) %
            25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357)).map
        (fun d => d == 1)))

/-- H2: every uniform probabilistic polynomial-time inverter succeeds in
inverting the squaring map modulo the RSA-2048 challenge modulus only with
negligible probability. -/
def H2 : Prop :=
  ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encodeInverterInput id invert) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n →
          inversionProbability
              (fun x : List Bool =>
                (Nat.digits 2
                    ((x.foldl (fun (acc : ℕ) (b : Bool) =>
                        2 * acc + (if b then (1 : ℕ) else 0)) 0 *
                      x.foldl (fun (acc : ℕ) (b : Bool) =>
                        2 * acc + (if b then (1 : ℕ) else 0)) 0) %
                      25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357)).map
                  (fun d => d == 1))
              invert n (coins.eval n) <
            1 / (n : ℚ) ^ k

-- Assembling the two hypotheses with the witness gives the statement.
end OMA.R_wpc_one_way_functions_R1
end
-- STEP wpc-one-way-functions.R1.H1
example : OMA.R_wpc_one_way_functions_R1.H1 := by
  unfold OMA.R_wpc_one_way_functions_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-one-way-functions.R1.H1
-- END wpc-one-way-functions.R1

-- ANC S wpc-prouhet-tarry-escott
section

/-!
# Ideal solutions of the Prouhet–Tarry–Escott problem

Source: https://en.wikipedia.org/wiki/Prouhet%E2%80%93Tarry%E2%80%93Escott_problem
Credit: @Andyi955

The Prouhet–Tarry–Escott problem asks for two disjoint multisets `A` and `B` of `n` integers each
whose first `k` power sums agree, that is `∑ a ∈ A, a ^ i = ∑ b ∈ B, b ^ i` for every
`i = 1, …, k`. It is known that `n` must be strictly greater than `k`, and solutions with
`k = n - 1` are called *ideal solutions*.

The source indexes by the size `n = k + 1` of each multiset, and reports that ideal solutions are
known for `3 ≤ n ≤ 10` and for `n = 12`, while no ideal solution is known for `n = 11` or for
`n ≥ 13`. The question posed in the catalogue is whether ideal solutions exist for every degree,
which is `main` below with the same indexing: `k` is the degree and each multiset has `k + 1`
elements.
-/

namespace OMA.S_wpc_prouhet_tarry_escott

/-- `IsIdealSolution k A B` holds when `A` and `B` are disjoint multisets of `k + 1` integers each
whose power sums agree for every exponent `i` with `1 ≤ i ≤ k`. Such a pair is an *ideal solution
of degree `k`*: for multisets of `k + 1` integers the exponent `k` is the largest one for which
agreement can be asked. -/
def IsIdealSolution (k : ℕ) (A B : Multiset ℤ) : Prop :=
  A.card = k + 1 ∧ B.card = k + 1 ∧ Disjoint A B ∧
    ∀ i ∈ Finset.Icc 1 k,
      (A.map (fun a => a ^ i)).sum = (B.map (fun b => b ^ i)).sum

/-- **Prouhet–Tarry–Escott problem**: for every degree `k` there are two disjoint multisets of
`k + 1` integers each whose power sums agree up to exponent `k`.

The source states this by size: ideal solutions are known for `3 ≤ n ≤ 10` and `n = 12`, and none
is known for `n = 11` or `n ≥ 13`, so the case `k = 10` and all `k ≥ 12` are open. -/
theorem main : ∀ k : ℕ, ∃ A B : Multiset ℤ, IsIdealSolution k A B := by
  sorry

end OMA.S_wpc_prouhet_tarry_escott


end

-- BEGIN wpc-prouhet-tarry-escott.R1
section

/-!
Reduction wpc-prouhet-tarry-escott.R1: ideal Prouhet–Tarry–Escott solutions, split by degree.

H1 is the classical range: ideal solutions are known for every degree `k ≤ 9` and for `k = 11`
(sizes `n = k + 1 ≤ 10` and `n = 12`; Prouhet, Tarry, Escott, Letac, Smyth, Kuosa, Meyrignac and
Chen). These are known cases, not progress on the problem.
H2 is the open remainder: degree `10` and every degree `k ≥ 12`.
-/

namespace OMA.R_wpc_prouhet_tarry_escott_R1

open OMA.S_wpc_prouhet_tarry_escott (IsIdealSolution)

/-- Ideal solutions exist in every degree `k ≤ 9` and in degree `11`. -/
def H1 : Prop :=
  ∀ k : ℕ, (k ≤ 9 ∨ k = 11) → ∃ A B : Multiset ℤ, IsIdealSolution k A B

/-- The open remainder: degree `10` and every degree `k ≥ 12`. -/
def H2 : Prop :=
  ∀ k : ℕ, (k = 10 ∨ 12 ≤ k) → ∃ A B : Multiset ℤ, IsIdealSolution k A B
end OMA.R_wpc_prouhet_tarry_escott_R1
end
-- STEP wpc-prouhet-tarry-escott.R1.H1
example : OMA.R_wpc_prouhet_tarry_escott_R1.H1 := by
  unfold OMA.R_wpc_prouhet_tarry_escott_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-prouhet-tarry-escott.R1.H1
-- END wpc-prouhet-tarry-escott.R1

-- ANC S wpc-vp-vs-vnp
section

/-!
# VP versus VNP (Valiant's conjecture)

Source: https://en.wikipedia.org/wiki/VP_vs._VNP_problem
Credit: @my-other-github-account (statement adaptation, not a claimed proof).

Definitions adapted from OpenAI, math, lean/ComparatorChallenges/VPVNP.lean,
commit 3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0.
Copyright OpenAI. License: https://www.apache.org/licenses/LICENSE-2.0
Changes: namespace and conjecture phrasing; arbitrary finite variable types
rather than the source theorem's fixed Fin n × Bool variable types.

We use the nonuniform exact-circuit reading over any fixed field. A family
has polynomially bounded arity and degree; its VNP verifier has polynomially
many Boolean witness variables. The conclusion exhibits a VNP family not
in VP. No permanent-completeness equivalence is asserted, so the restriction
to characteristic different from two needed for that equivalence is absent.
Subtraction and free scalar/variable inputs do not change polynomial-size
circuit classes. Arbitrary finite variable types allow renaming variables
without committing to a particular arity function.
-/

namespace OMA.S_wpc_vp_vs_vnp

open scoped Classical

/-- A table of `s` binary gates computes `p`. Variables and scalars are free, and the
output and later gates may reuse any previously available value. -/
def Computes {F σ : Type*} [Field F] (s : ℕ) (p : MvPolynomial σ F) : Prop :=
  ∃ v : Fin s → MvPolynomial σ F,
    let available (k : ℕ) (x : MvPolynomial σ F) :=
      (∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s, j.val < k ∧ v j = x
    available s p ∧ ∀ i : Fin s, ∃ a b, available i.val a ∧ available i.val b ∧
      (v i = a + b ∨ v i = a - b ∨ v i = a * b)

/-- A polynomial bound uniform in all sufficiently large indices. -/
def PolynomiallyBounded (f : ℕ → ℕ) : Prop := ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

/-- At each index a family has its own finite type of indeterminates. -/
abbrev Family (F : Type*) [Field F] (σ : ℕ → Type) := (n : ℕ) → MvPolynomial (σ n) F

variable {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- Arity and total degree grow at most polynomially with the index. -/
def PFamily (p : Family F σ) : Prop :=
  PolynomiallyBounded (fun n => Fintype.card (σ n)) ∧
    PolynomiallyBounded (fun n => (p n).totalDegree)

/-- VP consists of polynomial families computed by polynomial-size exact circuits. -/
def IsVP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n, Computes (s n) (p n)

/-- A VNP family sums a VP verifier over all Boolean assignments to its witness variables. -/
def IsVNP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ (W : ℕ → Type) (inst : ∀ n, Fintype (W n)) (g : Family F (fun n => σ n ⊕ W n)),
    PolynomiallyBounded (fun n => @Fintype.card _ (inst n)) ∧ IsVP g ∧ ∀ n,
      p n = ∑ y : W n → Bool, MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0))) (g n)


/-- Valiant's conjecture over every fixed field. -/
theorem main : ∀ (F : Type) [Field F],
    ∃ (σ : ℕ → Type) (inst : ∀ n, Fintype (σ n)) (p : Family F σ),
      @IsVNP F _ σ inst p ∧ ¬ @IsVP F _ σ inst p := by
  sorry

end OMA.S_wpc_vp_vs_vnp


end

-- BEGIN wpc-vp-vs-vnp.R1
section

/-! Directed Hamiltonian cycles, including the one-vertex loop.
Family adapted from OpenAI math, lean/OAI/Computability/VPVNP/Hamiltonian.lean,
3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). The two obligations
separate Boolean verification from an exact arithmetic circuit lower bound. -/
namespace OMA.R_wpc_vp_vs_vnp_R1
open OMA.S_wpc_vp_vs_vnp
open scoped Classical

def H1 : Prop := ∀ (F : Type) [Field F],
  IsVNP (σ := fun n => Fin n × Fin n) (fun n => (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => 0 < n ∧ π.IsCycleOn Set.univ),
      ∏ i, (MvPolynomial.X (i, π i) : MvPolynomial (Fin n × Fin n) F)))

def H2 : Prop := ∀ (F : Type) [Field F] (A d N : ℕ), ∃ n ≥ N, ∀ s ≤ A * n ^ d,
  ¬ Computes s (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => 0 < n ∧ π.IsCycleOn Set.univ),
      ∏ i, (MvPolynomial.X (i, π i) : MvPolynomial (Fin n × Fin n) F))
end OMA.R_wpc_vp_vs_vnp_R1
end
-- STEP wpc-vp-vs-vnp.R1.H1
example : OMA.R_wpc_vp_vs_vnp_R1.H1 := by
  unfold OMA.R_wpc_vp_vs_vnp_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-vp-vs-vnp.R1.H1
-- END wpc-vp-vs-vnp.R1

-- BEGIN wpc-vp-vs-vnp.R1.H2.R1
section

/-! Section 1 of "VP and VNP differ over every field" (OpenAI math,
3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0): a lower bound for the directed
Hamiltonian-cycle polynomial needs only countable algebraically closed fields, because an
exact circuit over any field can be relabeled, gate for gate, over such a field. -/
namespace OMA.R_wpc_vp_vs_vnp_R1_H2_R1
open OMA.S_wpc_vp_vs_vnp
open scoped Classical

def H1 : Prop := ∀ (F : Type) [Field F], ∃ (K : Type) (_ : Field K), IsAlgClosed K ∧ Countable K ∧
  ∀ n s : ℕ, Computes s (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => 0 < n ∧ π.IsCycleOn Set.univ),
      ∏ i, (MvPolynomial.X (i, π i) : MvPolynomial (Fin n × Fin n) F)) →
    Computes s (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => 0 < n ∧ π.IsCycleOn Set.univ),
      ∏ i, (MvPolynomial.X (i, π i) : MvPolynomial (Fin n × Fin n) K))

def H2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [Countable K] (A d N : ℕ), ∃ n ≥ N, ∀ s ≤ A * n ^ d,
  ¬ Computes s (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => 0 < n ∧ π.IsCycleOn Set.univ),
      ∏ i, (MvPolynomial.X (i, π i) : MvPolynomial (Fin n × Fin n) K))
end OMA.R_wpc_vp_vs_vnp_R1_H2_R1
end
-- STEP wpc-vp-vs-vnp.R1.H2.R1.H1
example : OMA.R_wpc_vp_vs_vnp_R1_H2_R1.H1 := by
  unfold OMA.R_wpc_vp_vs_vnp_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-vp-vs-vnp.R1.H2.R1.H1
-- END wpc-vp-vs-vnp.R1.H2.R1

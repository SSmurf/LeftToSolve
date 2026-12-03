import Mathlib
set_option maxHeartbeats 40000

-- BEGIN wpc-local-smoothing-conjecture.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2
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

-- BEGIN wpc-one-way-functions.R1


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

-- BEGIN wpc-prouhet-tarry-escott.R1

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

-- BEGIN wpc-vp-vs-vnp.R1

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

-- BEGIN wpc-vp-vs-vnp.R1.H2.R1.H2.R1
/-! Adapted from OpenAI math@3344da59991ed94f9ba711217b29c1d760badfa6, OAI/Computability/VPVNP/{UniversalMachine,PairedFamily,HamiltonianHardness,Separation}.lean, Apache-2.0. -/
namespace OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1
open OMA.S_wpc_vp_vs_vnp
open scoped Classical
def H1 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [Countable K]
    (p : Family K (fun n => Fin n × Bool)), IsVNP p → ∃ e M : ℕ,
    ∀ n ≥ M, ∃ m ≥ n, m ≤ n ^ e ∧ ∀ s, Computes s (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m) => 0 < m ∧ π.IsCycleOn Set.univ),
      ∏ i, (MvPolynomial.X (i, π i) : MvPolynomial (Fin m × Fin m) K)) → Computes s (p n)
def H2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [Countable K],
  ∃ p : Family K (fun n => Fin n × Bool), IsVNP p ∧ ∀ A d N : ℕ,
  ∃ n ≥ N, ∀ s ≤ A * n ^ d, ¬ Computes s (p n)
end OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1
-- STEP wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H1
example : OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H1
-- END wpc-vp-vs-vnp.R1.H2.R1.H2.R1

-- BEGIN wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H2.R1
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0, Copyright OpenAI. -/
namespace OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1
open OMA.S_wpc_vp_vs_vnp
open scoped Classical
def H1 : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra k R] (X I J : Type) [Fintype X] [Fintype I] [Fintype J]
  (T : X → I → J → Type) [∀ x i j, Fintype (T x i j)] (Y : ℕ) (f : R →ₗ[k] k)
  (l : J → R) (c : X → I → J → ℕ) (g : ∀ x i j, T x i j → R),
  f 1 = 1 →
  (∀ x i j, ∑ z, g x i j z = (c x i j : R)) →
  (∑ x, ∏ i, ∑ j, l j * (c x i j : R)) = (Y : R) →
  (Y : k) = 1 + ∑ x, ∑ h : I → J, ∑ z : (i : I) → T x i (h i), f (∏ i, l (h i) * g x i (h i) (z i)) → False
def H2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [Countable K],
  ∃ u : (n : ℕ) → (Fin n → Bool) → ℕ, let p : Family K (fun n => Fin n × Bool) := (fun n => ∑ x : Fin n → Bool, MvPolynomial.C (u n x : K) * ∏ i, MvPolynomial.X (i, x i))
  IsVNP p ∧ ∀ C : ℕ, 1 ≤ C → (∀ N, ∃ n ≥ N, ∃ s ≤ n^C, Computes s (p n)) →
  ∃ (k R : Type) (_ : Field k) (_ : CommRing R) (_ : Algebra k R) (X I J : Type) (_ : Fintype X) (_ : Fintype I) (_ : Fintype J)
  (T : X → I → J → Type) (_ : ∀ x i j, Fintype (T x i j)) (Y : ℕ) (f : R →ₗ[k] k)
  (l : J → R) (c : X → I → J → ℕ) (g : ∀ x i j, T x i j → R),
   f 1 = 1 ∧
   (∀ x i j, ∑ z, g x i j z = (c x i j : R)) ∧
   (∑ x, ∏ i, ∑ j, l j * (c x i j : R)) = (Y : R) ∧
   (Y : k) = 1 + ∑ x, ∑ h : I → J, ∑ z : (i : I) → T x i (h i), f (∏ i, l (h i) * g x i (h i) (z i))
end OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1
-- STEP wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H2.R1.H1
example : OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H2.R1.H1
-- END wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H2.R1

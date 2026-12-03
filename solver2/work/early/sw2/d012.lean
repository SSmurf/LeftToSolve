import Mathlib
import FormalConjectures.Millennium.RiemannHypothesis
import FormalConjectures.Paper.DisjointNPPairs
import FormalConjectures.Paper.Dubner
import FormalConjectures.Wikipedia.ElliottHalberstamConjecture
import FormalConjectures.Wikipedia.EllipticCurveRank
import FormalConjectures.Wikipedia.EllipticDivisibilitySequence
set_option maxHeartbeats 40000

-- BEGIN DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP.R2
section

/-! Use bounded universal verifier acceptance as the complete language. The
instance contains a fixed program prefix, the input, a unary certificate
bound and a unary clock. A fixed interpreter can guess the certificate and
simulate the program within the clock. The correctness obligation below
only constrains inputs on which the clock covers every candidate run.
The other obligation is a deterministic transducer for constructing these
padded instances. This route does not require conversion to Boolean formulas. -/

open ComplexityTheory DisjointNPPairs BitstringEncoding Turing

namespace OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2

def H1 : Prop :=
  ∃ U : DecisionProblem, U ∈ NP ∧
    ∀ (R : (List Bool × List Bool) → Bool)
      (M : TM2ComputableInPolyTime bitEncode bitEncode R),
      ∃ code : List Bool, ∀ (x : List Bool) (b t : ℕ),
        (∀ w : List Bool, w.length ≤ b → M.time.eval (bitEncode (x, w)).length ≤ t) →
        (U (delimit code ++ delimit x ++ List.replicate b true ++ [false] ++
          List.replicate t true) = true ↔ ∃ w : List Bool, w.length ≤ b ∧ R (x,w) = true)

def H2 : Prop :=
  ∀ (code : List Bool) (p q : Polynomial ℕ),
    IsPolyTime (fun x : List Bool => delimit code ++ delimit x ++
      List.replicate (p.eval x.length) true ++ [false] ++ List.replicate (q.eval x.length) true)

lemma wordLength (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change ([true,b,false] ++ bitEncode x).length = 3 * (x.length + 1)
    simp [ih, Nat.mul_add]

lemma pairLength (x w : List Bool) :
    (bitEncode (x,w)).length = 6 * x.length + 1 + 3 * w.length := by
  change (delimit (bitEncode x) ++ bitEncode w).length = _
  rw [List.length_append, length_delimit, wordLength, wordLength]
  omega
end OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2
end
-- STEP DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP.R2.H2
example : OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2.H2 := by
  unfold OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP.R2.H2
-- END DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP.R2

-- BEGIN DubnerConjecture.dubner_conjecture.R1
section

-- Reduction DubnerConjecture.dubner_conjecture.R1 of Dubner's conjecture
-- Credit: @prathameshnium

/-!
# Dubner's conjecture: a kernel-checked initial range, and the open rest

* `H1`: every even `n` with `4208 < n ≤ 10000` is the sum of two twin primes. Checked inside the
  Lean kernel by a verified trial-division search over packed witnesses.
* `H2`: the same for every even `n > 10000`. This is the open conjecture.
-/

namespace OMA.R_DubnerConjecture_dubner_conjecture_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, 4208 < n → n ≤ 10000 → Even n →
    ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → Even n →
    ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n
end OMA.R_DubnerConjecture_dubner_conjecture_R1
end
-- STEP DubnerConjecture.dubner_conjecture.R1.H1
example : OMA.R_DubnerConjecture_dubner_conjecture_R1.H1 := by
  unfold OMA.R_DubnerConjecture_dubner_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP DubnerConjecture.dubner_conjecture.R1.H1
-- END DubnerConjecture.dubner_conjecture.R1

-- BEGIN ERH.extended_riemann_hypothesis.R1
section

/-! An inverse-series criterion for the Dedekind zeta function.

The open disks of radius `3/2` centered at `2 + t i` reach every point in
the right half of the critical strip. The inverse germ can be computed in
the half-plane of absolute convergence. Its radius bound is the unresolved
estimate. Removing the point `1` preserves the connectedness of each disk.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1

open Complex Filter Set NumberField
open scoped Topology ENNReal NumberField

/-- Zero reflection in the critical strip, as supplied by the functional equation. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ), ERH.IsDedekindZeta K Z →
    ∀ z : ℂ, 0 < z.re → z.re < 1 / 2 → Z z = 0 → Z (1 - z) = 0

/-- Radius bound for the power series of the reciprocal of the regularized
Dirichlet series. The germ identity only uses values near real part two. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (t : ℝ),
    let c : ℂ := ⟨2, t⟩
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
      ENNReal.ofReal (3 / 2) ≤ p.radius ∧
      ∀ᶠ z in 𝓝 c, ((z - 1) * NumberField.dedekindZeta K z) * p.sum (z - c) = 1

/-- A number-field isomorphism preserves the count of integral ideals of each norm. -/
theorem dedekindZeta_eq_of_ringEquiv {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] (e : K ≃+* L) : dedekindZeta K = dedekindZeta L := by
  let r : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  let i : Ideal (𝓞 K) ≃ Ideal (𝓞 L) := (Ideal.relIsoOfBijective r.toRingHom r.bijective).symm.toEquiv
  have hnorm (I : Ideal (𝓞 K)) : Ideal.absNorm I = Ideal.absNorm (i I) :=
    Nat.card_congr (Ideal.quotientEquiv I (i I) r rfl).toEquiv
  have hcard (n : ℕ) : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      Nat.card {J : Ideal (𝓞 L) // Ideal.absNorm J = n} :=
    Nat.card_congr (i.subtypeEquiv fun I => by rw [hnorm I])
  funext z
  simp only [dedekindZeta, hcard]

theorem punctured_disk_preconnected (c a : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball c r \ {a}) := by
  let e := OpenPartialHomeomorph.univBall c r
  have hi : Function.Injective e := fun _ _ h => e.injOn (by simp [e]) (by simp [e]) h
  have hcount : (e ⁻¹' {a}).Countable := (countable_singleton a).preimage hi
  have hconn := hcount.isConnected_compl_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
  have hrange : Set.range e = Metric.ball c r := by
    simpa only [e, OpenPartialHomeomorph.univBall_source, image_univ,
      OpenPartialHomeomorph.univBall_target c hr] using e.image_source_eq_target
  have himage : e '' (e ⁻¹' {a})ᶜ = Metric.ball c r \ {a} := by
    rw [← preimage_compl, image_preimage_eq_inter_range, hrange, inter_comm]
    rfl
  rw [← himage]
  exact hconn.isPreconnected.image e (OpenPartialHomeomorph.continuous_univBall c r).continuousOn

theorem right_nonzero (K : Type) [Field K] [NumberField K]
    (Z : ℂ → ℂ) (hZ : ERH.IsDedekindZeta K Z) (hseries : H2)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs' : s.re < 1) : Z s ≠ 0 := by
  let c : ℂ := ⟨2, s.im⟩
  obtain ⟨p, hr, hp⟩ := hseries K s.im
  let U := Metric.ball c (3 / 2 : ℝ) \ {(1 : ℂ)}
  have hsub : U ⊆ Metric.eball c p.radius := by
    apply Set.Subset.trans Set.sdiff_subset
    rw [← Metric.eball_ofReal]
    exact Metric.eball_subset_eball hr
  have hg : AnalyticOnNhd ℂ (fun z => p.sum (z - c)) (Metric.eball c p.radius) := by
    simpa using p.analyticOnNhd.comp_sub c
  have hZA : AnalyticOnNhd ℂ Z U :=
    (hZ.1.analyticOnNhd isOpen_compl_singleton).mono fun _ hz => hz.2
  have hprod : AnalyticOnNhd ℂ (fun z => ((z - 1) * Z z) * p.sum (z - c)) U :=
    (((analyticOnNhd_id.sub analyticOnNhd_const).mul hZA).mul (hg.mono hsub))
  have hgerm : (fun z => ((z - 1) * Z z) * p.sum (z - c)) =ᶠ[𝓝 c] (fun _ => (1 : ℂ)) := by
    have hre : ∀ᶠ z in 𝓝 c, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num [c])
    filter_upwards [hre, hp] with z hz hprod
    simpa only [hZ.2 z hz] using hprod
  have hcU : c ∈ U := by
    refine ⟨Metric.mem_ball_self (by norm_num), ?_⟩
    intro hc
    have heq : (2 : ℝ) = 1 := congrArg Complex.re (Set.mem_singleton_iff.mp hc)
    norm_num at heq
  have hall := hprod.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (punctured_disk_preconnected c 1 (by norm_num)) hcU hgerm
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs'
  have hsU : s ∈ U := by
    refine ⟨?_, hs1⟩
    have hdiff : s - c = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
    change dist s c < 3 / 2
    rw [dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  intro hzero
  have hone : ((s - 1) * Z s) * p.sum (s - c) = 1 := hall hsU
  simp [hzero] at hone
end OMA.R_ERH_extended_riemann_hypothesis_R1
end
-- STEP ERH.extended_riemann_hypothesis.R1.H1
example : OMA.R_ERH_extended_riemann_hypothesis_R1.H1 := by
  unfold OMA.R_ERH_extended_riemann_hypothesis_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ERH.extended_riemann_hypothesis.R1.H1
-- END ERH.extended_riemann_hypothesis.R1

-- BEGIN ERH.extended_riemann_hypothesis.R2
section

/-!
# Dedekind zeros of low-degree and cyclotomic fields

Credit: @deepqntm. The first step transfers zeros of the indicated fields to primitive
Dirichlet L-functions. The second step is primitive Dirichlet GRH. It remains to continue the
reciprocal germ from 2 to each off-line strip point for the remaining number fields.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2

open NumberField Complex Filter Set
open scoped Topology

/-- Primitive character zero transfer for all quadratic, degree-one and cyclotomic fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (Module.finrank ℚ K ≤ 2 ∨ ∃ n : ℕ, 0 < n ∧ IsCyclotomicExtension {n} ℚ K) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s ≠ 1 → Z s = 0 →
    ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q), χ.IsPrimitive ∧ χ.LFunction s = 0

/-- The primitive critical-strip theorem of the Dirichlet GRH project. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- For a remaining field, continue the reciprocal of the convergent Euler product to each
off-line strip point on a connected neighborhood avoiding the pole. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (∀ n : ℕ, 0 < n → ¬ IsCyclotomicExtension {n} ℚ K) →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1 / 2 →
    ∃ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U ∧ IsPreconnected U ∧ U ⊆ ({1}ᶜ : Set ℂ) ∧
      (2 : ℂ) ∈ U ∧ s ∈ U ∧ DifferentiableOn ℂ F U ∧
      ∀ᶠ w in 𝓝 (2 : ℂ), dedekindZeta K w * F w = 1

/-- Ring isomorphism preserves ideal norms and the Dedekind series, as in reduction R1. -/
theorem dedekindZeta_eq_of_ringEquiv {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] (e : K ≃+* L) : dedekindZeta K = dedekindZeta L := by
  let r : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  let i : Ideal (𝓞 K) ≃ Ideal (𝓞 L) := (Ideal.relIsoOfBijective r.toRingHom r.bijective).symm.toEquiv
  have hnorm (I : Ideal (𝓞 K)) : Ideal.absNorm I = Ideal.absNorm (i I) :=
    Nat.card_congr (Ideal.quotientEquiv I (i I) r rfl).toEquiv
  have hcard (n : ℕ) : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      Nat.card {J : Ideal (𝓞 L) // Ideal.absNorm J = n} :=
    Nat.card_congr (i.subtypeEquiv fun I => by rw [hnorm I])
  funext z
  simp only [dedekindZeta, hcard]
end OMA.R_ERH_extended_riemann_hypothesis_R2
end
-- STEP ERH.extended_riemann_hypothesis.R2.H1
example : OMA.R_ERH_extended_riemann_hypothesis_R2.H1 := by
  unfold OMA.R_ERH_extended_riemann_hypothesis_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ERH.extended_riemann_hypothesis.R2.H1
-- END ERH.extended_riemann_hypothesis.R2

-- BEGIN ERH.extended_riemann_hypothesis.R2.H3.R1
section

/-!
# Cyclotomic subfields and reflection for the Dedekind reciprocal

Credit: @deepqntm.

A rational embedding into a cyclotomic field selects the fields whose Dedekind zeros can be
transferred to Dirichlet characters. For both families the functional equation reduces
zero exclusion to the half-strip to the right of the critical line. Removing the pole and
the isolated zeros of one continuation then gives a single domain for the reciprocal.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1

open Complex Filter NumberField Set
open scoped Topology

/-- Every zero of a cyclotomic subfield in the positive half-plane away from the pole
comes from a primitive Dirichlet character. The embedding may have proper image. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (K : Type) [Field K] [NumberField K],
    (K →ₐ[ℚ] CyclotomicField n ℚ) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta K Z →
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → Z s = 0 →
      ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q), χ.IsPrimitive ∧ χ.LFunction s = 0

/-- Primitive Dirichlet L-functions have no zeros in the open right half of the strip. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → χ.LFunction s ≠ 0

/-- For each field under consideration there exists a normalized Dedekind continuation
whose zeros in the open critical strip are invariant under `s ↦ 1 - s`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (∀ n : ℕ, 0 < n → ¬ IsCyclotomicExtension {n} ℚ K) →
    ∃ Z : ℂ → ℂ, ERH.IsDedekindZeta K Z ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → Z (1 - s) = 0

/-- The remaining right-half-strip zero exclusion, for fields admitting no rational
embedding into any cyclotomic field of positive level. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (¬ ∃ n : ℕ, 0 < n ∧ Nonempty (K →ₐ[ℚ] CyclotomicField n ℚ)) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta K Z →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → Z s ≠ 0

open scoped ComplexOrder in
/-- The nonzero class-number residue gives a point of convergence below 2. Positivity
of the ideal counts, including the contribution of the unit ideal, gives a nonzero value at 2. -/
theorem dedekindZeta_two_ne_zero (K : Type) [Field K] [NumberField K] :
    dedekindZeta K 2 ≠ 0 := by
  let a (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
  have hres : ((dedekindZeta_residue K : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast dedekindZeta_residue_ne_zero K
  have hnear := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne hres
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] 1, x < 2 :=
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hx, hn⟩ := (hlt.and hnear).exists
  have hsum : LSeriesSummable a (x : ℂ) := by
    by_contra hf
    exact hn (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable a x hf))
  have hpos : 0 < a 1 := by
    simp [a, Ideal.absNorm_eq_one_iff]
  have hbound : LSeries.abscissaOfAbsConv a < ((2 : ℝ) : EReal) :=
    hsum.abscissaOfAbsConv_le.trans_lt (by exact_mod_cast hx)
  change LSeries a 2 ≠ 0
  simpa only [ofReal_ofNat] using
    (LSeries.positive (a := a) (fun n => Nat.cast_nonneg _) hpos hbound).ne'

/-- The pole and the zeros form a countable exceptional set. Its open complement in the
complex plane is connected and carries the reciprocal wherever the continuation is nonzero. -/
theorem reciprocal_of_nonzero {K : Type} [Field K] [NumberField K] {Z : ℂ → ℂ}
    (hZ : ERH.IsDedekindZeta K Z) {s : ℂ} (hs : s ≠ 1) (hsZ : Z s ≠ 0) :
    ∃ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U ∧ IsPreconnected U ∧ U ⊆ ({1}ᶜ : Set ℂ) ∧
      (2 : ℂ) ∈ U ∧ s ∈ U ∧ DifferentiableOn ℂ F U ∧
      ∀ᶠ w in 𝓝 (2 : ℂ), dedekindZeta K w * F w = 1 := by
  let D := ({1}ᶜ : Set ℂ)
  let U := D ∩ Z ⁻¹' ({0}ᶜ : Set ℂ)
  have hrank : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  have hD : IsOpen D := isOpen_compl_singleton
  have h2D : (2 : ℂ) ∈ D := by norm_num [D]
  have h2Z : Z 2 ≠ 0 := (hZ.2 2 (by norm_num)) ▸ dedekindZeta_two_ne_zero K
  have h2U : (2 : ℂ) ∈ U := ⟨h2D, h2Z⟩
  have hU : IsOpen U := hZ.1.continuousOn.isOpen_inter_preimage hD isOpen_compl_singleton
  have hdisc : IsDiscrete ((Z ⁻¹' {0}) ∩ D) :=
    isDiscrete_of_codiscreteWithin ((hZ.1.analyticOnNhd hD).preimage_zero_mem_codiscreteWithin
      h2Z h2D (isConnected_compl_singleton_of_one_lt_rank hrank 1))
  have hzeros := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc
  have hbad : Uᶜ.Countable := by
    refine ((countable_singleton (1 : ℂ)).union hzeros).mono ?_
    intro w hw
    by_cases h : w = 1
    · exact Or.inl h
    · exact Or.inr ⟨Classical.byContradiction fun hn => hw ⟨h, hn⟩, h⟩
  have hconn : IsPreconnected U := by
    simpa only [compl_compl] using (hbad.isConnected_compl_of_one_lt_rank hrank).isPreconnected
  refine ⟨U, fun w => (Z w)⁻¹, hU, hconn, inter_subset_left, h2U, ⟨hs, hsZ⟩,
    (hZ.1.mono inter_subset_left).inv (fun _ hw => hw.2), ?_⟩
  filter_upwards [hU.mem_nhds h2U, (isOpen_lt continuous_const continuous_re).mem_nhds
    (show 1 < (2 : ℂ).re by norm_num)] with w hw hwre
  rw [← hZ.2 w hwre]
  exact mul_inv_cancel₀ hw.2
end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1
end
-- STEP ERH.extended_riemann_hypothesis.R2.H3.R1.H1
example : OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1.H1 := by
  unfold OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ERH.extended_riemann_hypothesis.R2.H3.R1.H1
-- STEP ERH.extended_riemann_hypothesis.R2.H3.R1.H3
example : OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1.H3 := by
  unfold OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ERH.extended_riemann_hypothesis.R2.H3.R1.H3
-- END ERH.extended_riemann_hypothesis.R2.H3.R1

-- BEGIN ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1
section

/-! Use the maximal globally centered Mangoldt discrepancy, in the form
used in @kimihiro64's Apache-2.0 bombieri-vinogradov formalization
(commit 7a1748306e026825ed6a5555516cc2f28989b2ac).
Finite Abel summation removes the logarithmic weight. The higher prime
powers cost at most ψ(x)−ϑ(x) per modulus, which Chebyshev's bound absorbs
for every exponent strictly below one half. -/
namespace OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1

open Finset Real Filter ArithmeticFunction ElliottHalberstamConjecture

/-- The maximal weighted estimate, centered at the global Mangoldt sum. -/
def H1 : Prop := ∀ θ : ℝ, θ < 1/2 → ∀ A : ℝ, 0 < A → ∃ C > (0:ℝ),
  ∀ x : ℕ, 2 < x → ∃ M : ℕ → ℝ,
  (∀ q ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
    |∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)
      - 1 / q.totient) * (Λ n : ℝ)| ≤ M q) ∧
  ∑ q ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, M q ≤ C*x/(Real.log x)^A

/-- Finite partial summation for bounded coefficients: remove higher prime
powers, then remove log p using monotonicity of its reciprocal. -/
def H2 : Prop := ∀ (x : ℕ) (f : ℕ → ℝ) (M : ℝ), 2 ≤ x →
  (∀ n ≤ x, |f n| ≤ 1) →
  (∀ t ≤ x, |∑ n ∈ Icc 1 t, f n * (Λ n : ℝ)| ≤ M) →
  |∑ p ∈ Nat.primesLE x, f p| ≤ (M + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2

lemma power_saving {θ A : ℝ} (ht : θ < 1/2) (ha : 0<A) :
    ∃ D > (0:ℝ), ∀ x : ℕ, 2<x →
      (⌊(x:ℝ)^θ⌋₊:ℝ) * (Chebyshev.psi x - Chebyshev.theta x) ≤ D*x/(Real.log x)^A := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := max c 1
  have hk : 0<K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let e := (1/2-θ)/A
  have he : 0<e := div_pos (sub_pos.mpr ht) ha
  refine ⟨K/e^A,by positivity,?_⟩
  intro x hx
  have xp : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have xl : (1:ℝ)<x := by exact_mod_cast (by omega : 1<x)
  have lg := log_pos xl
  have lw := rpow_le_rpow lg.le (log_natCast_le_rpow_div x he) ha.le
  rw [div_rpow (by positivity) he.le, ← rpow_mul xp.le] at lw
  have expid : θ + 1/2 + e*A = 1 := by dsimp [e]; field_simp; ring
  apply (le_div_iff₀ (rpow_pos_of_pos lg A)).2
  calc
    _ ≤ ((x:ℝ)^θ * (K*sqrt x)) * (Real.log x)^A := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg lg.le A)
      refine (mul_le_mul_of_nonneg_left ((hc x).trans (mul_le_mul_of_nonneg_right
        (le_max_left c 1) (sqrt_nonneg _))) (Nat.cast_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (rpow_nonneg xp.le θ)) (mul_nonneg hk.le (sqrt_nonneg _))
    _ ≤ ((x:ℝ)^θ * (K*sqrt x)) * (x^(e*A)/e^A) := by gcongr
    _ = K/e^A*((x:ℝ)^θ*x^(1/2:ℝ)*x^(e*A)) := by rw [sqrt_eq_rpow]; ring
    _ = _ := by rw [← rpow_add xp,← rpow_add xp,expid,rpow_one]

lemma residue_sum (x q : ℕ) (a : (ZMod q)ˣ) :
    (∑ n ∈ Nat.primesLE x, ((if (n : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)
      - 1/q.totient)) = (x.primeCountingMod q a:ℝ) - (x.primeCounting:ℝ)/q.totient := by
  have sets : ((Nat.primesLE x).filter fun n : ℕ => (n : ZMod q) = (a : ZMod q)) =
      ((range (x+1)).filter fun n : ℕ => n.Prime ∧ (n : ZMod q) = (a : ZMod q)) := by
    ext n
    simp only [mem_filter,Nat.mem_primesLE,mem_range,Nat.lt_succ_iff,and_assoc]
  rw [sum_sub_distrib, sum_boole,sets,Nat.primeCountingMod,sum_const,nsmul_eq_mul,
    Nat.primesLE_card_eq_primeCounting]
  ring
end OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1
end
-- STEP ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H2
example : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1.H2 := by
  unfold OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H2
-- END ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1

-- BEGIN EllipticCurveRank.RatEllipticCurve._02062_le_density_rank_zero.R1
section

/-! Finite counting argument for Theorem 5 of Bhargava and Shankar,
arXiv:1312.7859. The pointwise inequality and slack constants follow the
suggestion of @MechaNuggan. The two remaining inputs concern the selected
Selmer family and divisibility of a finitely generated group, respectively. -/

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Finset Filter

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1

def H1 : Prop := ∀ᶠ H : ℕ in atTop,
  ∃ (U F : Finset RatEllipticCurve) (s : RatEllipticCurve → ℕ),
    (U : Set RatEllipticCurve) = heightLE H ∧ U.Nonempty ∧ F ⊆ U ∧
    54999 * U.card ≤ 100000 * F.card ∧
    49999 * F.card ≤ 100000 * (F.filter fun E => Even (s E)).card ∧
    100000 * (∑ E ∈ F, 5 ^ s E) ≤ 600001 * F.card ∧
    ∀ E ∈ F, s E = 0 → Function.Surjective (fun P : E.toWeierstrass.Point => 5 • P)

def H2 : Prop := ∀ E : RatEllipticCurve,
  Function.Surjective (fun P : E.toWeierstrass.Point => 5 • P) → E.rank = 0

lemma weight (k : ℕ) :
    5 + (if Even k then 20 else 0) ≤ 5^k + (if k=0 then 24 else 0) := by
  rcases k with _ | k
  · decide
  rcases k with _ | k
  · decide
  have h := Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ k+2 by omega)
  change 5 + (if Even (k+2) then 20 else 0) ≤ 5^(k+2) + (if k+2=0 then 24 else 0)
  rw [if_neg (by omega : k+2 ≠ 0), add_zero]
  split <;> omega

lemma tally {α : Type*} (F : Finset α) (s : α → ℕ) :
    5*F.card + 20*(F.filter fun E => Even (s E)).card ≤
      (∑ E ∈ F, 5^s E) + 24*(F.filter fun E => s E=0).card := by
  have h := Finset.sum_le_sum (s := F) (fun E _ => weight (s E))
  simpa [Finset.sum_add_distrib, ← Finset.sum_filter, Nat.mul_comm] using h
end OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1
end
-- STEP EllipticCurveRank.RatEllipticCurve._02062_le_density_rank_zero.R1.H2
example : OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1.H2 := by
  unfold OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP EllipticCurveRank.RatEllipticCurve._02062_le_density_rank_zero.R1.H2
-- END EllipticCurveRank.RatEllipticCurve._02062_le_density_rank_zero.R1

-- BEGIN EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1
section

/-! Finite moment argument for Bhargava and Shankar's rank-zero-or-one bound.
The odd 5-Selmer ranks contribute four units of size beyond the baseline one.
Every Mordell–Weil rank at least two contributes a further 24 units. -/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1

open Finset Filter
open EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open scoped BigOperators

private theorem charge (r s : ℕ) (hrs : r ≤ s) :
    25 + 4 * (if Odd s then 1 else 0) - 24 * (if r = 0 ∨ r = 1 then 1 else 0) ≤
      (5 : ℝ) ^ s := by
  by_cases hr : r = 0 ∨ r = 1
  · simp only [hr, if_true]
    by_cases hs : Odd s
    · have hs1 : 1 ≤ s := by
        by_contra! hn
        have : s = 0 := by omega
        simp [this] at hs
      rw [if_pos hs]
      calc _ = (5 : ℝ) ^ (1 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hs1
    · rw [if_neg hs]
      calc _ = (5 : ℝ) ^ (0 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.zero_le s)
  · simp only [hr, if_false, mul_zero, sub_zero]
    have h₂ : 2 ≤ s := by omega
    by_cases hs : Odd s
    · have h₃ : 3 ≤ s := by
        by_contra! hn
        have heq : s = 2 := by omega
        subst s
        exact (by decide : ¬ Odd (2 : ℕ)) hs
      rw [if_pos hs]
      calc _ ≤ (5 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) h₃
    · rw [if_neg hs]
      calc _ = (5 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) h₂

private theorem finite_density
    (T : Finset RatEllipticCurve) (s : RatEllipticCurve → ℕ)
    (dominate : ∀ E ∈ T, E.rank ≤ s E)
    (hmean : (∑ E ∈ T, (5 : ℝ) ^ s E) ≤ 6.00001 * (T.card : ℝ))
    (hodd : 0.27504 * (T.card : ℝ) ≤ ((T.filter fun E ↦ Odd (s E)).card : ℝ)) :
    0.8375 * (T.card : ℝ) ≤ ((T.filter fun E ↦ E.rank = 0 ∨ E.rank = 1).card : ℝ) := by
  let G := T.filter fun E ↦ E.rank = 0 ∨ E.rank = 1
  let O := T.filter fun E ↦ Odd (s E)
  have odds : (∑ E ∈ T, if Odd (s E) then (1 : ℝ) else 0) = (O.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [O]
  have goods : (∑ E ∈ T, if E.rank = 0 ∨ E.rank = 1 then (1 : ℝ) else 0) = (G.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [G]
  let weight (E : RatEllipticCurve) : ℝ :=
    25 + 4 * (if Odd (s E) then 1 else 0) - 24 * (if E.rank = 0 ∨ E.rank = 1 then 1 else 0)
  have hsum : (∑ E ∈ T, weight E) =
      25 * (T.card : ℝ) + 4 * (O.card : ℝ) - 24 * (G.card : ℝ) := by
    dsimp [weight]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, odds, goods]
    simp [mul_comm]
  have cost : 25 * (T.card : ℝ) + 4 * (O.card : ℝ) - 24 * (G.card : ℝ) ≤
      ∑ E ∈ T, (5 : ℝ) ^ s E := by
    rw [← hsum]
    exact Finset.sum_le_sum fun E hE ↦ charge E.rank (s E) (dominate E hE)
  change 0.8375 * (T.card : ℝ) ≤ (G.card : ℝ)
  have pos : 0 ≤ (T.card : ℝ) := by positivity
  linarith [cost, hmean, show 0.27504 * (T.card : ℝ) ≤ (O.card : ℝ) from hodd]

/-- The height-bounded reduced Weierstrass models form nonempty finite sets at large heights. -/
def H1 : Prop :=
  ∀ᶠ H : ℕ in atTop, (heightLE H).Finite ∧ (heightLE H).Nonempty

/-- The two required 5-Selmer statistics, with rational slack.
The global mean comes from Bhargava–Shankar's Theorem 1. The odd
population uses Theorem 6 together with the Selmer parity theorem. -/
def H2 : Prop :=
  ∃ s : RatEllipticCurve → ℕ, (∀ E, E.rank ≤ s E) ∧
    ∀ᶠ H : ℕ in atTop, ∀ T : Finset RatEllipticCurve, (T : Set RatEllipticCurve) = heightLE H →
      (∑ E ∈ T, (5 : ℝ) ^ s E) ≤ 6.00001 * (T.card : ℝ) ∧
      0.27504 * (T.card : ℝ) ≤ ((T.filter fun E ↦ Odd (s E)).card : ℝ)
end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1
end
-- STEP EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H1
example : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1.H1 := by
  unfold OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H1
-- END EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1

-- BEGIN EllipticCurveRank.RatEllipticCurve.card_heightLE_div_pow_five_div_six_tensto.R1
section

/-! # Counting reduced coefficient pairs and removing the singular ones -/
-- Credit: @steveDOTdigital
namespace OMA.R_EllipticCurveRank_RatEllipticCurve_card_heightLE_div_pow_five_div_six_tensto_R1
open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter Set
open scoped Topology

-- The lattice-point sieve for the simultaneous fourth- and sixth-power exclusions.
def H1 : Prop := Tendsto (fun H : ℕ =>
    (({z : ℤ × ℤ | max (4*z.1.natAbs^3) (27*z.2.natAbs^2) ≤ H ∧
      ∀ p : ℕ, p.Prime → ¬ ((p^4 : ℤ) ∣ z.1 ∧ (p^6 : ℤ) ∣ z.2)}.ncard : ℝ) / (H : ℝ)^(5/6 : ℝ)))
    atTop (𝓝 (2^(4/3 : ℝ)*3^(-3/2 : ℝ)/(riemannZeta 10).re))

-- The zero-discriminant locus is negligible on the volume scale.
def H2 : Prop := Tendsto (fun H : ℕ =>
    (({z : ℤ × ℤ | (max (4*z.1.natAbs^3) (27*z.2.natAbs^2) ≤ H ∧
      ∀ p : ℕ, p.Prime → ¬ ((p^4 : ℤ) ∣ z.1 ∧ (p^6 : ℤ) ∣ z.2)) ∧
      4*z.1^3+27*z.2^2 = 0}.ncard : ℝ) / (H : ℝ)^(5/6 : ℝ))) atTop (𝓝 0)
end OMA.R_EllipticCurveRank_RatEllipticCurve_card_heightLE_div_pow_five_div_six_tensto_R1
end
-- STEP EllipticCurveRank.RatEllipticCurve.card_heightLE_div_pow_five_div_six_tensto.R1.H1
example : OMA.R_EllipticCurveRank_RatEllipticCurve_card_heightLE_div_pow_five_div_six_tensto_R1.H1 := by
  unfold OMA.R_EllipticCurveRank_RatEllipticCurve_card_heightLE_div_pow_five_div_six_tensto_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP EllipticCurveRank.RatEllipticCurve.card_heightLE_div_pow_five_div_six_tensto.R1.H1
-- STEP EllipticCurveRank.RatEllipticCurve.card_heightLE_div_pow_five_div_six_tensto.R1.H2
example : OMA.R_EllipticCurveRank_RatEllipticCurve_card_heightLE_div_pow_five_div_six_tensto_R1.H2 := by
  unfold OMA.R_EllipticCurveRank_RatEllipticCurve_card_heightLE_div_pow_five_div_six_tensto_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP EllipticCurveRank.RatEllipticCurve.card_heightLE_div_pow_five_div_six_tensto.R1.H2
-- END EllipticCurveRank.RatEllipticCurve.card_heightLE_div_pow_five_div_six_tensto.R1

-- ANC R EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1
section

/-! Reduction of Goldfeld's conjecture for rank r >= 2 (Smith 2025) to showing that both
positive (real quadratic) twists of rank >= 2 and negative (imaginary quadratic) twists of
rank >= 2 have natural density 0. In `main`, we bound the count of rank-r twists by the sum
of positive and negative twists of rank >= 2, normalize by `ncard_twistIndexLE H = 2 * H`,
and apply the squeeze theorem (`tendsto_of_tendsto_of_tendsto_of_le_of_le'`). -/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1

open EllipticCurveRank Filter Topology

/-- Positive quadratic twists of `E` with Mordell-Weil rank at least 2 have natural density 0. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve,
    atTop.Tendsto
      (fun H : ℕ ↦ ({d : ℤ | 0 < d ∧ d ≤ (H : ℤ) ∧ 2 ≤ E.twistRank d}.ncard / (H : ℝ)))
      (𝓝 0)

/-- Negative quadratic twists of `E` with Mordell-Weil rank at least 2 have natural density 0. -/
def H2 : Prop :=
  ∀ E : RatEllipticCurve,
    atTop.Tendsto
      (fun H : ℕ ↦ ({d : ℤ | -(H : ℤ) ≤ d ∧ d < 0 ∧ 2 ≤ E.twistRank d}.ncard / (H : ℝ)))
      (𝓝 0)
end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1
end

-- BEGIN EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H1.R1
section

/-! Reduction from integral twists to positive squarefree twist parameters.
The square classes with a fixed square multiplier have limiting density zero.
The summable majorant 1/b² justifies summing those densities. -/
namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1
open EllipticCurveRank Finset Filter
open scoped Topology Classical

/-- Squarefree positive twists of Mordell–Weil rank at least two, the
density-zero consequence of Smith's theorem for squarefree parameters. -/
def H1 : Prop := ∀ E : RatEllipticCurve,
  Tendsto (fun H : ℕ => (((Icc 1 H).filter (fun a : ℕ => Squarefree a ∧
    2 ≤ E.twistRank (a:ℤ))).card:ℝ)/H) atTop (𝓝 0)

/-- Multiplication of the twist parameter by a nonzero square gives an
isomorphism of groups of rational points. -/
def H2 : Prop := ∀ E : RatEllipticCurve, ∀ a b : ℕ, 0 < a → 0 < b →
  Nonempty ((E.quadraticTwist ((b^2*a:ℕ):ℤ)).Point ≃+ (E.quadraticTwist (a:ℤ)).Point)

lemma square_saturation (T : ℕ → Prop)
    (invar : ∀ a b : ℕ, 0 < a → 0 < b → T (b^2*a) → T a)
    (density : Tendsto (fun H : ℕ => (((Icc 1 H).filter (fun a => Squarefree a ∧ T a)).card:ℝ)/H)
      atTop (𝓝 0)) :
    Tendsto (fun H : ℕ => (((Icc 1 H).filter T).card:ℝ)/H) atTop (𝓝 0) := by
  classical
  let A := fun H : ℕ => (Icc 1 H).filter (fun a => Squarefree a ∧ T a)
  let f (H b : ℕ) : ℝ := ((A (H / b^2)).card:ℝ)/H
  have Ac (m : ℕ) : (A m).card ≤ m := by
    simpa [Nat.card_Icc] using card_le_card (filter_subset (fun a => Squarefree a ∧ T a) (Icc 1 m))
  have nonneg (H b : ℕ) : 0 ≤ f H b := by dsimp [f]; positivity
  have fbound (H b : ℕ) : ‖f H b‖ ≤ 1/(b:ℝ)^2 := by
    rw [Real.norm_of_nonneg (nonneg H b)]
    by_cases h0 : H = 0
    · simp [h0,f]
    by_cases b0 : b = 0
    · simp [b0,f,A]
    have Hpos : (0:ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero h0
    have bpos : (0:ℝ) < (b:ℝ)^2 := by positivity
    have le := (Nat.mul_le_mul_right (b^2) (Ac (H/b^2))).trans (Nat.div_mul_le_self H (b^2))
    apply (div_le_div_iff₀ Hpos bpos).mpr
    simpa using (show ((A (H/b^2)).card:ℝ)*(b:ℝ)^2 ≤ (H:ℝ) by exact_mod_cast le)
  have key (b : ℕ) : Tendsto (fun H : ℕ => f H b) atTop (𝓝 0) := by
    by_cases b0 : b = 0
    · simp [b0,f,A]
    have L := Nat.tendsto_div_const_atTop (pow_ne_zero 2 b0)
    have upper := density.comp L
    apply squeeze_zero' (Eventually.of_forall (fun H => nonneg H b)) _ upper
    filter_upwards [L.eventually_ge_atTop 1] with H hp
    have le : H/b^2 ≤ H := Nat.div_le_self _ _
    have p : (0:ℝ) < (H/b^2:ℕ) := by exact_mod_cast (show 0 < H/b^2 by omega)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) p (by exact_mod_cast le)
  have dom := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have result := tendsto_tsum_of_dominated_convergence (f:=f) (g:=fun _ : ℕ => (0:ℝ))
    dom key (Eventually.of_forall fbound)
  have total : Tendsto (fun H : ℕ => ∑' b,f H b) atTop (𝓝 0) := by simpa using result
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ total
  filter_upwards [eventually_ge_atTop 1] with H hH
  let V := (Icc 1 H).filter T
  let S (b : ℕ) := (A (H/b^2)).image (fun a => b^2*a)
  have sub : V ⊆ (Icc 1 H).biUnion S := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hn,nt⟩
    obtain ⟨np,nH⟩ := mem_Icc.mp hn
    obtain ⟨a,b,ap,bp,eq,sa⟩ := Nat.sq_mul_squarefree_of_pos np
    have b2 : b ≤ b^2 := by simpa [sq] using Nat.le_mul_of_pos_right b bp
    have bH : b ≤ H := b2.trans ((Nat.le_mul_of_pos_right _ ap).trans (eq ▸ nH))
    refine mem_biUnion.mpr ⟨b,mem_Icc.mpr ⟨bp,bH⟩,mem_image.mpr ⟨a,?_,eq⟩⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ap,(Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩,
      sa,invar a b ap bp (eq ▸ nt)⟩
    simpa [Nat.mul_comm] using eq.trans_le nH
  have le : V.card ≤ ∑ b ∈ Icc 1 H,(A (H/b^2)).card :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))
  have sum : Summable (f H) := Summable.of_norm_bounded dom (fbound H)
  calc
    (V.card:ℝ)/H ≤ ((∑ b ∈ Icc 1 H,(A (H/b^2)).card:ℕ):ℝ)/H := by gcongr
    _ = ∑ b ∈ Icc 1 H,f H b := by simp [f,Nat.cast_sum,sum_div]
    _ ≤ _ := sum.sum_le_tsum _ (fun b _ => nonneg H b)
end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1
end
-- STEP EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H1.R1.H2
example : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1.H2 := by
  unfold OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H1.R1.H2
-- END EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H1.R1

-- BEGIN EllipticCurveRank.WeierstrassCurve.rank_claudeAlpogeHowell31.R1
section

-- Reduction EllipticCurveRank.WeierstrassCurve.rank_claudeAlpogeHowell31.R1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1

def H1 : Prop := 31 ≤ Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.claudeAlpogeHowell31.Point

def H2 : Prop := Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.claudeAlpogeHowell31.Point ≤ 31
end OMA.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1
end
-- STEP EllipticCurveRank.WeierstrassCurve.rank_claudeAlpogeHowell31.R1.H1
example : OMA.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1.H1 := by
  unfold OMA.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP EllipticCurveRank.WeierstrassCurve.rank_claudeAlpogeHowell31.R1.H1
-- END EllipticCurveRank.WeierstrassCurve.rank_claudeAlpogeHowell31.R1

-- ANC R EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1
section

/-!
A local rank-of-apparition formula and an archimedean height estimate imply
the primitive divisor theorem. Both inputs concern the part supported away
from a finite exceptional set, so they accommodate a change of model.
-/
namespace OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1

open EllipticDivisibilitySequence Filter Finset Real

/-- Good primes divide precisely the multiples of their first index, with
the usual additive valuation increment under multiplication of that index. -/
def H1 : Prop := ∀ W : ℤ → ℤ, IsNonsingularEDS W →
    (∀ n : ℤ, n ≠ 0 → W n ≠ 0) → ∃ S : Finset ℕ,
    ∀ p ∉ S, p.Prime → (∃ n : ℕ, 0 < n ∧ p ∣ (W n).natAbs) →
    ∃ r : ℕ, 0 < r ∧ (∀ n : ℕ, 0 < n → (p ∣ (W n).natAbs ↔ r ∣ n)) ∧
      ∀ k : ℕ, 0 < k → (W (↑(r*k):ℤ)).natAbs.factorization p =
        (W (r:ℤ)).natAbs.factorization p + k.factorization p

/-- After removing exceptional primes, the logarithmic size divided by
the square of the index tends to a positive height. Further finite
exclusions are allowed. -/
def H2 : Prop := ∀ W : ℤ → ℤ, IsNonsingularEDS W →
    (∀ n : ℤ, n ≠ 0 → W n ≠ 0) → ∃ S₀ : Finset ℕ, ∀ S : Finset ℕ, S₀ ⊆ S →
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      let z := (W n).natAbs
      (∑ p ∈ z.primeFactors \ S, (z.factorization p:ℝ)*log p)/(n:ℝ)^2)
      atTop (nhds c)


/-- An old prime can be charged to an immediate proper divisor, apart
from its valuation in the index itself. -/
theorem oldCharge {w : ℕ → ℕ} {p r n k : ℕ}
    (_hr : 0 < r) (hk : 0 < k) (hkn : k < n) (hpk : p ∣ w k) (hpn : p ∣ w n)
    (rank : ∀ m, 0 < m → (p ∣ w m ↔ r ∣ m))
    (lift : ∀ a : ℕ, 0 < a → (w (r*a)).factorization p =
        (w r).factorization p + a.factorization p) :
    ∃ q ∈ Finset.Icc 2 n, (w n).factorization p ≤
      n.factorization p + (w (n/q)).factorization p := by
  have hn : 0 < n := hk.trans hkn
  have rk : r ≤ k := Nat.le_of_dvd hk ((rank k hk).mp hpk)
  obtain ⟨a,ha⟩ := (rank n hn).mp hpn
  have a1 : 1 < a := by
    by_contra! h
    interval_cases a <;> simp_all
    omega
  obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  obtain ⟨b,hb⟩ := dq
  have bp : 0 < b := by by_contra! h; simp_all
  have qn : q ≤ n := (Nat.le_of_dvd (by omega : 0 < a) ⟨b,hb⟩).trans
    (Nat.le_of_dvd hn ⟨r,by simpa [Nat.mul_comm] using ha⟩)
  have quo : n/q = r*b := by
    rw [ha,hb,show r*(q*b)=(r*b)*q by ring,Nat.mul_div_cancel _ pq.pos]
  have v := lift a (by omega)
  have small := lift b bp
  have va := (Nat.factorization_le_iff_dvd (by omega : a ≠ 0) hn.ne').mpr
    (show a ∣ n from ⟨r,by simpa [Nat.mul_comm] using ha⟩) p
  refine ⟨q,Finset.mem_Icc.mpr ⟨pq.two_le,qn⟩,?_⟩
  rw [quo,small]
  rw [←ha] at v
  omega

/-- Summing only selected primes cannot increase the log of the retained
part, even when the selected primes came from another sequence term. -/
theorem weightSubset (z : ℕ) (U S : Finset ℕ) (away : ∀ p ∈ U, p ∉ S) :
    ∑ p ∈ U, (z.factorization p:ℝ)*log p ≤
    ∑ p ∈ z.primeFactors \ S, (z.factorization p:ℝ)*log p := by
  classical
  let V := z.primeFactors \ S
  let f (p : ℕ) : ℝ := (z.factorization p:ℝ)*log p
  have non (p : ℕ) : 0 ≤ f p := mul_nonneg (by positivity) (log_natCast_nonneg p)
  have eqn : ∑ p ∈ U ∩ V, f p = ∑ p ∈ U, f p := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro p hp hnot
    have nf : p ∉ z.primeFactors := by
      intro hf
      exact hnot (Finset.mem_inter.mpr ⟨hp,Finset.mem_sdiff.mpr ⟨hf,away p hp⟩⟩)
    have zero : z.factorization p = 0 := by
      by_contra h
      exact nf (by change p ∈ z.factorization.support; exact Finsupp.mem_support_iff.mpr h)
    simp [f,zero]
  change ∑ p ∈ U, f p ≤ ∑ p ∈ V, f p
  rw [←eqn]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun p _ _ => non p)


/-- Without a new prime, the retained logarithm is bounded by the log of
the index plus the retained logarithms at smaller quotients. -/
theorem oldSum (w : ℕ → ℕ) (S : Finset ℕ) (n : ℕ)
    (charge : ∀ p ∈ (w n).primeFactors \ S, ∃ q ∈ Finset.Icc 2 n,
      (w n).factorization p ≤ n.factorization p + (w (n/q)).factorization p) :
    let L (m : ℕ) := ∑ p ∈ (w m).primeFactors \ S, ((w m).factorization p:ℝ)*log p
    L n ≤ log n + ∑ q ∈ Finset.Icc 2 n, L (n/q) := by
  classical
  let U := (w n).primeFactors \ S
  let Q := Finset.Icc 2 n
  let f (z p : ℕ) : ℝ := (z.factorization p:ℝ)*log p
  let L (m : ℕ) := ∑ p ∈ (w m).primeFactors \ S, f (w m) p
  have non (z p : ℕ) : 0 ≤ f z p := mul_nonneg (by positivity) (log_natCast_nonneg p)
  have away : ∀ p ∈ U, p ∉ S := fun _ hp => (Finset.mem_sdiff.mp hp).2
  have single (p : ℕ) (hp : p ∈ U) :
      f (w n) p ≤ f n p + ∑ q ∈ Q, f (w (n/q)) p := by
    obtain ⟨q,hq,h⟩ := charge p hp
    have v : ((w n).factorization p:ℝ) ≤ (n.factorization p:ℝ)+((w (n/q)).factorization p:ℝ) := by exact_mod_cast h
    have pick := Finset.single_le_sum (f := fun i => f (w (n/i)) p) (fun i _ => non _ _) hq
    calc f (w n) p ≤ f n p + f (w (n/q)) p := by
            simpa [f,add_mul] using mul_le_mul_of_nonneg_right v (log_natCast_nonneg p)
         _ ≤ _ := add_le_add_right pick _
  have correction : ∑ p ∈ U, f n p ≤ log n := by
    have t := weightSubset n U ∅ (by simp)
    simpa [f,Real.log_nat_eq_sum_factorization n,Finsupp.sum,Nat.support_factorization] using t
  change ∑ p ∈ U, f (w n) p ≤ log n + ∑ q ∈ Q, L (n/q)
  calc
    _ ≤ ∑ p ∈ U, (f n p + ∑ q ∈ Q, f (w (n/q)) p) := Finset.sum_le_sum single
    _ = (∑ p ∈ U, f n p) + ∑ q ∈ Q, ∑ p ∈ U, f (w (n/q)) p := by
      rw [Finset.sum_add_distrib,Finset.sum_comm (s := U) (t := Q)]
    _ ≤ _ := add_le_add correction (Finset.sum_le_sum fun q _ => weightSubset (w (n/q)) U S away)


/-- A finite initial segment contributes a single uniform additive error
when a positive quadratic limit is used at smaller divisor indices. -/
theorem quadraticApprox (L : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (lim : Tendsto (fun n : ℕ => L n/(n:ℝ)^2) atTop (nhds c)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 0 < n →
      |L n-c*(n:ℝ)^2| ≤ c/10*(n:ℝ)^2+D := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp lim (c/10) (by positivity)
  let D := ∑ i ∈ Finset.range N, |L i-c*(i:ℝ)^2|
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨D,hD,?_⟩
  intro n hn
  by_cases h : N ≤ n
  · have near := (hN n h).le
    rw [Real.dist_eq] at near
    have sq : 0 < (n:ℝ)^2 := by positivity
    have eqn : L n-c*(n:ℝ)^2 = (L n/(n:ℝ)^2-c)*(n:ℝ)^2 := by
      field_simp
    rw [eqn,abs_mul,abs_of_pos sq]
    linarith [mul_le_mul_of_nonneg_right near sq.le]
  · have mem := Finset.mem_range.mpr (lt_of_not_ge h)
    have bound : |L n-c*(n:ℝ)^2| ≤ D := Finset.single_le_sum (fun i _ => abs_nonneg (L i-c*(i:ℝ)^2)) mem
    linarith [show 0 ≤ c/10*(n:ℝ)^2 by positivity]


/-- An elementary telescoping bound, retaining the saving in the first term. -/
theorem reciprocalSquares (n : ℕ) (hn : 2 ≤ n) :
    ∑ q ∈ Finset.Icc 2 n, 1/(q:ℝ)^2 ≤ 3/4 - 1/(n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n+1)]
    have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have step : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
      field_simp
      nlinarith
    push_cast
    linarith

/-- A uniformly quadratically approximated size eventually exceeds the
entire divisor bound, including all additive errors from small indices. -/
theorem heightGap (L : ℕ → ℝ) (c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D)
    (height : ∀ m : ℕ, 0 < m → |L m-c*(m:ℝ)^2| ≤ c/10*(m:ℝ)^2+D) :
    ∀ᶠ n : ℕ in atTop, log n + ∑ q ∈ Finset.Icc 2 n, L (n/q) < L n := by
  obtain ⟨M,hM⟩ := exists_nat_gt (40*(1+2*D)/c)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 2] with n hm hn
  let Q := Finset.Icc 2 n
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have np : (0:ℝ) < n := by linarith
  have size : 40*(1+2*D) < c*n := by
    have h := hM.trans_le (show (M:ℝ) ≤ n by exact_mod_cast hm)
    simpa [mul_comm] using (div_lt_iff₀ hc).mp h
  have each (q : ℕ) (hq : q ∈ Q) : L (n/q) ≤
      (11*c/10*(n:ℝ)^2)*(1/(q:ℝ)^2)+D := by
    obtain ⟨q2,qn⟩ := Finset.mem_Icc.mp hq
    have qpos : 0 < q := by omega
    have hsmall := (abs_le.mp (height (n/q) (Nat.div_pos qn qpos))).2
    have qR : (0:ℝ) < q := by exact_mod_cast qpos
    have divR : (↑(n/q):ℝ) ≤ (n:ℝ)/q := by
      apply (le_div_iff₀ qR).mpr
      exact_mod_cast Nat.div_mul_le_self n q
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ↑(n/q)) divR 2
    have step := mul_le_mul_of_nonneg_left sq (show 0 ≤ 11*c/10 by positivity)
    rw [div_pow] at step
    nlinarith [show (11*c/10*(n:ℝ)^2)*(1/(q:ℝ)^2) = 11*c/10*((n:ℝ)^2/(q:ℝ)^2) by ring]
  have total := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at total
  have weight : ∑ q ∈ Q, 1/(q:ℝ)^2 ≤ 3/4 := (reciprocalSquares n hn).trans (sub_le_self _ (by positivity))
  have weighted := mul_le_mul_of_nonneg_left weight (show 0 ≤ 11*c/10*(n:ℝ)^2 by positivity)
  have count : Q.card ≤ n := by simp [Q,Nat.card_Icc]
  have drift : (Q.card:ℝ)*D ≤ (n:ℝ)*D := mul_le_mul_of_nonneg_right (by exact_mod_cast count) hD
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  have low := (abs_le.mp (height n (by omega))).1
  have logle : log (n:ℝ) ≤ n := (Real.log_le_sub_one_of_pos np).trans (by linarith)
  have big := mul_lt_mul_of_pos_right size np
  have err := mul_le_mul_of_nonneg_right n1 hD
  change log (n:ℝ) + ∑ q ∈ Q, L (n/q) < L n
  nlinarith only [total,weighted,drift,low,logle,big,err,hD]
end OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1
end

-- BEGIN EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H1.R1
section

/-! The Ward relation controls the support of each good prime. The two
remaining local statements treat multipliers prime to the residue
characteristic and one multiplication by that characteristic. -/
namespace OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H1_R1
open EllipticDivisibilitySequence

/-- Prime-to-p multipliers are units in the formal group parameter. -/
def H1 : Prop := ∀ W : ℤ → ℤ, IsNonsingularEDS W →
  (∀ i : ℤ, i ≠ 0 → W i ≠ 0) → ∃ S : Finset ℕ, ∀ p ∉ S, p.Prime →
  ∀ n k : ℕ, 0 < n → 0 < k → p ∣ (W n).natAbs → p.Coprime k →
    (W (↑(n*k):ℤ)).natAbs.factorization p = (W (n:ℤ)).natAbs.factorization p

/-- Multiplication by p raises the local valuation by one away from finitely many primes. -/
def H2 : Prop := ∀ W : ℤ → ℤ, IsNonsingularEDS W →
  (∀ i : ℤ, i ≠ 0 → W i ≠ 0) → ∃ S : Finset ℕ, ∀ p ∉ S, p.Prime →
  ∀ n : ℕ, 0 < n → p ∣ (W n).natAbs →
    (W (↑(n*p):ℤ)).natAbs.factorization p = (W (n:ℤ)).natAbs.factorization p + 1

/-- The least positive zero of W modulo p divides every other positive zero.
The single exceptional factor W(3) ensures the residue following that zero is nonzero. -/
theorem ward_rank {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    {p : ℕ} (hp : p.Prime) (h3 : ¬ p ∣ (W 3).natAbs)
    (ex : ∃ n : ℕ, 0 < n ∧ p ∣ (W n).natAbs) :
    ∃ r : ℕ, 0 < r ∧ ∀ n : ℕ, 0 < n → (p ∣ (W n).natAbs ↔ r ∣ n) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let z (i : ℤ) : ZMod p := W i
  have zero (i : ℤ) : z i = 0 ↔ p ∣ (W i).natAbs := by
    change ((W i : ℤ) : ZMod p) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  have one : z 1 = 1 := by simp [z,h1]
  have three : z 3 ≠ 0 := fun e ↦ h3 ((zero _).mp e)
  have ward (a b : ℤ) : z (a+b)*z (a-b) =
      z (a+1)*z (a-1)*z b^2 - z (b+1)*z (b-1)*z a^2 := by
    have rel := hw.1 a b 1
    simp only [IsEllipticNet.rel, add_zero, h1, mul_one] at rel
    have eq : W (a+b)*W (a-b) =
        W (a+1)*W (a-1)*W b^2 - W (b+1)*W (b-1)*W a^2 := by
      linear_combination rel
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_pow,z] using
      congrArg (fun a : ℤ ↦ (a : ZMod p)) eq
  let r := Nat.find ex
  have hfound : 0 < r ∧ p ∣ (W r).natAbs := Nat.find_spec ex
  have zr : z (r : ℤ) = 0 := (zero _).mpr hfound.2
  have r2 : 2 ≤ r := by
    by_contra h
    have er : r = 1 := by omega
    simp [er,one] at zr
  have before (j : ℕ) (hj : 0 < j) (hjr : j < r) : z (j : ℤ) ≠ 0 := by
    intro e
    exact Nat.find_min ex hjr ⟨hj,(zero _).mp e⟩
  have zm : z ((r : ℤ)-1) ≠ 0 := by
    have eq : ((r-1 : ℕ) : ℤ) = (r:ℤ)-1 := by omega
    rw [← eq]
    exact before _ (by omega) (by omega)
  have adjacent (a : ℤ) (ha : z a ≠ 0) (hn : z (a+1)=0) : z (a+2) ≠ 0 := by
    intro h
    have v := ward a 2
    norm_num only [h,hn,show (2:ℤ)+1=3 by decide,show (2:ℤ)-1=1 by decide,one,
      mul_one,zero_mul] at v
    exact (mul_ne_zero three (pow_ne_zero 2 ha)) (by linear_combination v)
  have zp : z ((r:ℤ)+1) ≠ 0 := by
    have v := adjacent ((r:ℤ)-1) zm (by simpa using zr)
    simpa only [show (r:ℤ)-1+2=(r:ℤ)+1 by ring] using v
  have advance (a : ℤ) (ha : z a ≠ 0) : z (a+r) ≠ 0 := by
    intro h
    have v := ward a (r:ℤ)
    simp [h,zr,zp,zm,ha] at v
  have progression (j : ℕ) (hj : 0<j) (hjr : j<r) (k : ℕ) :
      z (↑(k*r+j):ℤ) ≠ 0 := by
    induction k with
    | zero => simpa using before j hj hjr
    | succ k ih =>
      have v := advance (↑(k*r+j):ℤ) ih
      have idx : (k+1)*r+j=(k*r+j)+r := by rw [Nat.add_mul,one_mul]; omega
      rw [idx,Nat.cast_add]
      exact v
  refine ⟨r,hfound.1,?_⟩
  intro n hn
  constructor
  · intro h
    by_contra hd
    have hm : n%r ≠ 0 := fun hz ↦ hd (Nat.dvd_of_mod_eq_zero hz)
    have bad := progression (n%r) (by omega) (Nat.mod_lt _ hfound.1) (n/r)
    have eq : n/r*r+n%r=n := by rw [Nat.mul_comm (n/r),Nat.div_add_mod]
    rw [eq] at bad
    exact bad ((zero _).mpr h)
  · intro h
    have hZ : (r:ℤ) ∣ (n:ℤ) := Int.natCast_dvd_natCast.mpr h
    have hW := hw.2 _ _ hZ
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs] at hfound ⊢
    exact dvd_trans hfound.2 hW
end OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H1_R1
end
-- STEP EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H1.R1.H1
example : OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H1_R1.H1 := by
  unfold OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H1.R1.H1
-- STEP EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H1.R1.H2
example : OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H1_R1.H2 := by
  unfold OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H1.R1.H2
-- END EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H1.R1

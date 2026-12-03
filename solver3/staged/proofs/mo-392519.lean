import OMAStatements.S_mo_392519
import Mathlib

namespace OMA.S_mo_392519.Proof

open Filter Topology
open scoped ContDiff

/-- The model function for a profile `s`, a weight `a` and a correction `c`: its zero set is the
graph of `s`. -/
noncomputable def F (s a c : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  a p.1 * (p.2 - s p.1) * Real.exp (c p.1 * (p.2 - s p.1))

section derivs

variable {s s1 s2 a a1 a2 c c1 c2 : ℝ → ℝ}

lemma dF1 (hs : ∀ x, HasDerivAt s (s1 x) x) (ha : ∀ x, HasDerivAt a (a1 x) x)
    (hc : ∀ x, HasDerivAt c (c1 x) x) :
    d1 (F s a c) = fun p => Real.exp (c p.1 * (p.2 - s p.1)) *
      (a1 p.1 * (p.2 - s p.1) - a p.1 * s1 p.1 +
        a p.1 * (p.2 - s p.1) * (c1 p.1 * (p.2 - s p.1) - c p.1 * s1 p.1)) := by
  funext p
  have hh : HasDerivAt (fun t => p.2 - s t) (-s1 p.1) p.1 := (hs p.1).const_sub p.2
  have hah : HasDerivAt (fun t => a t * (p.2 - s t)) _ p.1 := (ha p.1).mul hh
  have hch : HasDerivAt (fun t => c t * (p.2 - s t)) _ p.1 := (hc p.1).mul hh
  have hE : HasDerivAt (fun t => Real.exp (c t * (p.2 - s t))) _ p.1 := hch.exp
  have hF : HasDerivAt (fun t => a t * (p.2 - s t) * Real.exp (c t * (p.2 - s t))) _ p.1 :=
    hah.mul hE
  exact (hF.congr_deriv (by ring)).deriv

lemma dF2 : d2 (F s a c) = fun p =>
    a p.1 * Real.exp (c p.1 * (p.2 - s p.1)) * (1 + c p.1 * (p.2 - s p.1)) := by
  funext p
  have hh : HasDerivAt (fun t : ℝ => t - s p.1) 1 p.2 := (hasDerivAt_id p.2).sub_const _
  have hah : HasDerivAt (fun t : ℝ => a p.1 * (t - s p.1)) _ p.2 := hh.const_mul (a p.1)
  have hch : HasDerivAt (fun t : ℝ => c p.1 * (t - s p.1)) _ p.2 := hh.const_mul (c p.1)
  have hE : HasDerivAt (fun t : ℝ => Real.exp (c p.1 * (t - s p.1))) _ p.2 := hch.exp
  have hF : HasDerivAt (fun t : ℝ => a p.1 * (t - s p.1) * Real.exp (c p.1 * (t - s p.1))) _
      p.2 := hah.mul hE
  exact (hF.congr_deriv (by ring)).deriv

lemma d11 (hs : ∀ x, HasDerivAt s (s1 x) x) (hs1 : ∀ x, HasDerivAt s1 (s2 x) x)
    (ha : ∀ x, HasDerivAt a (a1 x) x) (ha1 : ∀ x, HasDerivAt a1 (a2 x) x)
    (hc : ∀ x, HasDerivAt c (c1 x) x) (hc1 : ∀ x, HasDerivAt c1 (c2 x) x)
    (p : ℝ × ℝ) (h0 : p.2 - s p.1 = 0) :
    d1 (d1 (F s a c)) p =
      2 * a p.1 * c p.1 * s1 p.1 ^ 2 - 2 * a1 p.1 * s1 p.1 - a p.1 * s2 p.1 := by
  rw [dF1 hs ha hc]
  have hh : HasDerivAt (fun t => p.2 - s t) (-s1 p.1) p.1 := (hs p.1).const_sub p.2
  have hah : HasDerivAt (fun t => a t * (p.2 - s t)) _ p.1 := (ha p.1).mul hh
  have hch : HasDerivAt (fun t => c t * (p.2 - s t)) _ p.1 := (hc p.1).mul hh
  have hE : HasDerivAt (fun t => Real.exp (c t * (p.2 - s t))) _ p.1 := hch.exp
  have ha1h : HasDerivAt (fun t => a1 t * (p.2 - s t)) _ p.1 := (ha1 p.1).mul hh
  have has1 : HasDerivAt (fun t => a t * s1 t) _ p.1 := (ha p.1).mul (hs1 p.1)
  have hc1h : HasDerivAt (fun t => c1 t * (p.2 - s t)) _ p.1 := (hc1 p.1).mul hh
  have hcs1 : HasDerivAt (fun t => c t * s1 t) _ p.1 := (hc p.1).mul (hs1 p.1)
  have hK : HasDerivAt (fun t => c1 t * (p.2 - s t) - c t * s1 t) _ p.1 := hc1h.sub hcs1
  have hL : HasDerivAt (fun t => a t * (p.2 - s t) * (c1 t * (p.2 - s t) - c t * s1 t)) _ p.1 :=
    hah.mul hK
  have hG : HasDerivAt (fun t => a1 t * (p.2 - s t) - a t * s1 t +
      a t * (p.2 - s t) * (c1 t * (p.2 - s t) - c t * s1 t)) _ p.1 := (ha1h.sub has1).add hL
  have hT : HasDerivAt (fun t => Real.exp (c t * (p.2 - s t)) *
      (a1 t * (p.2 - s t) - a t * s1 t +
        a t * (p.2 - s t) * (c1 t * (p.2 - s t) - c t * s1 t))) _ p.1 := hE.mul hG
  refine (hT.congr_deriv ?_).deriv
  simp only [h0, mul_zero, Real.exp_zero]
  ring

lemma d21 (p : ℝ × ℝ) (h0 : p.2 - s p.1 = 0)
    (hs : ∀ x, HasDerivAt s (s1 x) x) (ha : ∀ x, HasDerivAt a (a1 x) x)
    (hc : ∀ x, HasDerivAt c (c1 x) x) :
    d2 (d1 (F s a c)) p = a1 p.1 - 2 * a p.1 * c p.1 * s1 p.1 := by
  rw [dF1 hs ha hc]
  have hh : HasDerivAt (fun t : ℝ => t - s p.1) 1 p.2 := (hasDerivAt_id p.2).sub_const _
  have hch : HasDerivAt (fun t : ℝ => c p.1 * (t - s p.1)) _ p.2 := hh.const_mul (c p.1)
  have hE : HasDerivAt (fun t : ℝ => Real.exp (c p.1 * (t - s p.1))) _ p.2 := hch.exp
  have ha1h : HasDerivAt (fun t : ℝ => a1 p.1 * (t - s p.1) - a p.1 * s1 p.1) _ p.2 :=
    (hh.const_mul (a1 p.1)).sub_const _
  have hah : HasDerivAt (fun t : ℝ => a p.1 * (t - s p.1)) _ p.2 := hh.const_mul (a p.1)
  have hK : HasDerivAt (fun t : ℝ => c1 p.1 * (t - s p.1) - c p.1 * s1 p.1) _ p.2 :=
    (hh.const_mul (c1 p.1)).sub_const _
  have hL : HasDerivAt (fun t : ℝ => a p.1 * (t - s p.1) *
      (c1 p.1 * (t - s p.1) - c p.1 * s1 p.1)) _ p.2 := hah.mul hK
  have hG : HasDerivAt (fun t : ℝ => a1 p.1 * (t - s p.1) - a p.1 * s1 p.1 +
      a p.1 * (t - s p.1) * (c1 p.1 * (t - s p.1) - c p.1 * s1 p.1)) _ p.2 := ha1h.add hL
  have hT : HasDerivAt (fun t : ℝ => Real.exp (c p.1 * (t - s p.1)) *
      (a1 p.1 * (t - s p.1) - a p.1 * s1 p.1 +
        a p.1 * (t - s p.1) * (c1 p.1 * (t - s p.1) - c p.1 * s1 p.1))) _ p.2 := hE.mul hG
  refine (hT.congr_deriv ?_).deriv
  simp only [h0, mul_zero, Real.exp_zero]
  ring

lemma d12 (p : ℝ × ℝ) (h0 : p.2 - s p.1 = 0)
    (hs : ∀ x, HasDerivAt s (s1 x) x) (ha : ∀ x, HasDerivAt a (a1 x) x)
    (hc : ∀ x, HasDerivAt c (c1 x) x) :
    d1 (d2 (F s a c)) p = a1 p.1 - 2 * a p.1 * c p.1 * s1 p.1 := by
  rw [dF2]
  have hh : HasDerivAt (fun t => p.2 - s t) (-s1 p.1) p.1 := (hs p.1).const_sub p.2
  have hch : HasDerivAt (fun t => c t * (p.2 - s t)) _ p.1 := (hc p.1).mul hh
  have hE : HasDerivAt (fun t => Real.exp (c t * (p.2 - s t))) _ p.1 := hch.exp
  have haE : HasDerivAt (fun t => a t * Real.exp (c t * (p.2 - s t))) _ p.1 := (ha p.1).mul hE
  have hG : HasDerivAt (fun t => 1 + c t * (p.2 - s t)) _ p.1 := hch.const_add 1
  have hT : HasDerivAt (fun t => a t * Real.exp (c t * (p.2 - s t)) *
      (1 + c t * (p.2 - s t))) _ p.1 := haE.mul hG
  refine (hT.congr_deriv ?_).deriv
  simp only [h0, mul_zero, Real.exp_zero]
  ring

lemma d22 (p : ℝ × ℝ) (h0 : p.2 - s p.1 = 0) :
    d2 (d2 (F s a c)) p = 2 * a p.1 * c p.1 := by
  rw [dF2]
  have hh : HasDerivAt (fun t : ℝ => t - s p.1) 1 p.2 := (hasDerivAt_id p.2).sub_const _
  have hch : HasDerivAt (fun t : ℝ => c p.1 * (t - s p.1)) _ p.2 := hh.const_mul (c p.1)
  have hE : HasDerivAt (fun t : ℝ => Real.exp (c p.1 * (t - s p.1))) _ p.2 := hch.exp
  have haE : HasDerivAt (fun t : ℝ => a p.1 * Real.exp (c p.1 * (t - s p.1))) _ p.2 :=
    hE.const_mul (a p.1)
  have hG : HasDerivAt (fun t : ℝ => 1 + c p.1 * (t - s p.1)) _ p.2 := hch.const_add 1
  have hT : HasDerivAt (fun t : ℝ => a p.1 * Real.exp (c p.1 * (t - s p.1)) *
      (1 + c p.1 * (t - s p.1))) _ p.2 := haE.mul hG
  refine (hT.congr_deriv ?_).deriv
  simp only [h0, mul_zero, Real.exp_zero]
  ring

end derivs

/-- The weight `1 / sqrt (1 + s' ^ 2)`. -/
noncomputable def A (s : ℝ → ℝ) (x : ℝ) : ℝ := 1 / Real.sqrt (1 + deriv s x ^ 2)

/-- The correction `- s' ^ 2 * s'' / (2 * (1 + s' ^ 2) ^ 2)`. -/
noncomputable def C (s : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv s x ^ 2 * deriv (deriv s) x) / (2 * (1 + deriv s x ^ 2) ^ 2)

lemma W_pos (s : ℝ → ℝ) (x : ℝ) : 0 < 1 + deriv s x ^ 2 := by positivity

lemma smooth_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  (contDiff_infty_iff_deriv.1 hg).2

lemma hasDeriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℝ) : HasDerivAt g (deriv g x) x :=
  ((contDiff_infty_iff_deriv.1 hg).1 x).hasDerivAt

lemma smooth_A {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (A s) := by
  have hW : ContDiff ℝ ∞ fun x => 1 + deriv s x ^ 2 := contDiff_const.add ((smooth_deriv hs).pow 2)
  exact contDiff_const.div (hW.sqrt fun x => (W_pos s x).ne')
    fun x => (Real.sqrt_pos.2 (W_pos s x)).ne'

lemma smooth_C {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (C s) := by
  have h1 := smooth_deriv hs
  have h2 := smooth_deriv h1
  exact (((h1.pow 2).mul h2).neg).div (contDiff_const.mul ((contDiff_const.add (h1.pow 2)).pow 2))
    fun x => by have := W_pos s x; positivity

lemma A_sq (s : ℝ → ℝ) (x : ℝ) : A s x * A s x = 1 / (1 + deriv s x ^ 2) := by
  unfold A
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (W_pos s x).le]

lemma A_deriv {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (x : ℝ) :
    A s x * deriv (A s) x = -(deriv s x * deriv (deriv s) x) / (1 + deriv s x ^ 2) ^ 2 := by
  have h1 := hasDeriv (smooth_deriv hs) x
  have hW : HasDerivAt (fun x => 1 + deriv s x ^ 2)
      (2 * deriv s x * deriv (deriv s) x) x := by
    refine ((h1.pow 2).const_add 1).congr_deriv ?_
    simp
  have hq := hW.sqrt (W_pos s x).ne'
  have hA : HasDerivAt (A s) (-(2 * deriv s x * deriv (deriv s) x /
      (2 * Real.sqrt (1 + deriv s x ^ 2))) / Real.sqrt (1 + deriv s x ^ 2) ^ 2) x := by
    have := hq.inv (Real.sqrt_pos.2 (W_pos s x)).ne'
    refine (this.congr_of_eventuallyEq ?_)
    exact Filter.Eventually.of_forall fun y => by simp [A]
  rw [hA.deriv]
  have hsq : Real.sqrt (1 + deriv s x ^ 2) ^ 2 = 1 + deriv s x ^ 2 := Real.sq_sqrt (W_pos s x).le
  have hpos := Real.sqrt_pos.2 (W_pos s x)
  unfold A
  rw [hsq]
  field_simp
  rw [hsq]

/-- The function attached to a smooth profile `s`. -/
noncomputable def G (s : ℝ → ℝ) : ℝ × ℝ → ℝ := F s (A s) (C s)

lemma smooth_G {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (G s) := by
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 - s p.1 := contDiff_snd.sub (hs.comp contDiff_fst)
  exact (((smooth_A hs).comp contDiff_fst).mul hh).mul
    ((((smooth_C hs).comp contDiff_fst).mul hh).exp)

lemma G_zero_iff (s : ℝ → ℝ) (p : ℝ × ℝ) : G s p = 0 ↔ p.2 - s p.1 = 0 := by
  have hA : A s p.1 ≠ 0 := (div_pos one_pos (Real.sqrt_pos.2 (W_pos s p.1))).ne'
  simp [G, F, hA, Real.exp_ne_zero]

lemma G_props {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (p : ℝ × ℝ) (h0 : p.2 - s p.1 = 0) :
    d1 (G s) p ^ 2 + d2 (G s) p ^ 2 = 1 ∧
    d1 (d1 (G s)) p * d1 (G s) p + d2 (d1 (G s)) p * d2 (G s) p = 0 ∧
    d1 (d2 (G s)) p * d1 (G s) p + d2 (d2 (G s)) p * d2 (G s) p = 0 := by
  have hs0 := hasDeriv hs
  have hs1 := hasDeriv (smooth_deriv hs)
  have ha0 := hasDeriv (smooth_A hs)
  have ha1 := hasDeriv (smooth_deriv (smooth_A hs))
  have hc0 := hasDeriv (smooth_C hs)
  have hc1 := hasDeriv (smooth_deriv (smooth_C hs))
  have e1 : d1 (G s) p = -(A s p.1 * deriv s p.1) := by
    have := congrFun (dF1 (c := C s) hs0 ha0 hc0) p
    rw [G, this, h0]
    simp
  have e2 : d2 (G s) p = A s p.1 := by
    have := congrFun (dF2 (s := s) (a := A s) (c := C s)) p
    rw [G, this, h0]
    simp
  have e11 := d11 hs0 hs1 ha0 ha1 hc0 hc1 p h0
  have e21 := d21 p h0 hs0 ha0 hc0
  have e12 := d12 p h0 hs0 ha0 hc0
  have e22 := d22 (a := A s) (c := C s) p h0
  have hAA := A_sq s p.1
  have hAD := A_deriv hs p.1
  have hW := W_pos s p.1
  have hC : C s p.1 = -(deriv s p.1 ^ 2 * deriv (deriv s) p.1) / (2 * (1 + deriv s p.1 ^ 2) ^ 2) :=
    rfl
  rw [show G s = F s (A s) (C s) from rfl] at e1 e2 ⊢
  rw [e11, e21, e12, e22, e1, e2]
  generalize A s p.1 = a at *
  generalize deriv (A s) p.1 = a' at *
  generalize C s p.1 = c at *
  generalize deriv s p.1 = u at *
  generalize deriv (deriv s) p.1 = v at *
  refine ⟨?_, ?_, ?_⟩
  · have : (-(a * u)) ^ 2 + a ^ 2 = a * a * (1 + u ^ 2) := by ring
    rw [this, hAA]
    field_simp
  · have : (2 * a * c * u ^ 2 - 2 * a' * u - a * v) * -(a * u) + (a' - 2 * a * c * u) * a =
        -2 * (a * a) * c * u * (1 + u ^ 2) + a * a' * (1 + 2 * u ^ 2) + a * a * u * v := by ring
    rw [this, hAA, hAD, hC]
    field_simp
    ring
  · have : (a' - 2 * a * c * u) * -(a * u) + 2 * a * c * a =
        -(a * a') * u + 2 * (a * a) * c * (1 + u ^ 2) := by ring
    rw [this, hAA, hAD, hC]
    field_simp
    ring

/-- The smoothed absolute value with parameter `e`. -/
noncomputable def S (e : ℝ) (x : ℝ) : ℝ := Real.sqrt (x ^ 2 + e ^ 2)

lemma smooth_S {e : ℝ} (he : 0 < e) : ContDiff ℝ ∞ (S e) := by
  have h : ContDiff ℝ ∞ fun x : ℝ => x ^ 2 + e ^ 2 := (contDiff_id.pow 2).add contDiff_const
  exact h.sqrt fun x => by positivity

lemma S_bounds {e : ℝ} (he : 0 < e) (x : ℝ) : abs (S e x - abs x) ≤ e := by
  have h1 : abs x ≤ S e x := by
    unfold S
    refine Real.abs_le_sqrt ?_
    nlinarith [sq_nonneg e]
  have h2 : S e x ≤ |x| + e := by
    unfold S
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg x, sq_abs x]
  rw [abs_le]
  constructor <;> linarith

lemma hausdorff_le {e : ℝ} (he : 0 < e) :
    Metric.hausdorffEDist (G (S e) ⁻¹' {0}) {p : ℝ × ℝ | p.2 = |p.1|} ≤ ENNReal.ofReal e := by
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · intro p hp
    have hp' : p.2 - S e p.1 = 0 := (G_zero_iff (S e) p).1 hp
    refine ⟨(p.1, |p.1|), rfl, ?_⟩
    rw [edist_dist, Prod.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [dist_self, Real.dist_eq]
    rw [show p.2 = S e p.1 by linarith]
    exact max_le he.le (S_bounds he p.1)
  · intro p hp
    have hp' : p.2 = |p.1| := hp
    refine ⟨(p.1, S e p.1), (G_zero_iff (S e) _).2 (sub_self _), ?_⟩
    rw [edist_dist, Prod.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [dist_self, Real.dist_eq]
    rw [hp', abs_sub_comm]
    exact max_le he.le (S_bounds he p.1)

end OMA.S_mo_392519.Proof

open OMA.S_mo_392519.Proof Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_392519.main := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  refine ⟨fun n => G (S (1 / ((n : ℝ) + 1))), fun n => smooth_G (smooth_S (hpos n)), ?_, ?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [ENNReal.ofReal_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
      fun n => hausdorff_le (hpos n)
  · intro n p hp
    exact (G_props (smooth_S (hpos n)) p ((G_zero_iff _ p).1 hp)).1
  · intro n p hp
    exact (G_props (smooth_S (hpos n)) p ((G_zero_iff _ p).1 hp)).2

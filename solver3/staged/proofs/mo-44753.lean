import OMAStatements.S_mo_44753
import Mathlib

namespace OMA.S_mo_44753.Proof

open OMA.S_mo_44753 Filter
open scoped Topology

theorem strong : ∀ (e : Expr) (a b : ℂ) (used : Bool), DualEval e a b used →
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), e.DefinedAt z) ∧ Tendsto e.eval (𝓝[≠] 0) (𝓝 a) ∧
      (used = false → HasDerivAt e.eval b 0 ∧ e.eval 0 = a) := by
  intro e a b used h
  induction h with
  | var =>
    refine ⟨Eventually.of_forall fun _ => trivial, ?_, fun _ => ⟨?_, rfl⟩⟩
    · exact (tendsto_id (x := 𝓝 (0 : ℂ))).mono_left nhdsWithin_le_nhds
    · exact hasDerivAt_id 0
  | const c =>
    exact ⟨Eventually.of_forall fun _ => trivial, tendsto_const_nhds,
      fun _ => ⟨hasDerivAt_const 0 c, rfl⟩⟩
  | @add f g a b c d u v hf hg ihf ihg =>
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [ihf.1, ihg.1] with z h1 h2
      exact ⟨h1, h2⟩
    · exact ihf.2.1.add ihg.2.1
    · intro huv
      rw [Bool.or_eq_false_iff] at huv
      obtain ⟨h1, h2⟩ := ihf.2.2 huv.1
      obtain ⟨h3, h4⟩ := ihg.2.2 huv.2
      refine ⟨h1.add h3, ?_⟩
      show f.eval 0 + g.eval 0 = a + c
      rw [h2, h4]
  | @neg f a b u hf ihf =>
    refine ⟨ihf.1, ihf.2.1.neg, ?_⟩
    intro hu
    obtain ⟨h1, h2⟩ := ihf.2.2 hu
    refine ⟨h1.neg, ?_⟩
    show -f.eval 0 = -a
    rw [h2]
  | @mul f g a b c d u v hf hg ihf ihg =>
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [ihf.1, ihg.1] with z h1 h2
      exact ⟨h1, h2⟩
    · exact ihf.2.1.mul ihg.2.1
    · intro huv
      rw [Bool.or_eq_false_iff] at huv
      obtain ⟨h1, h2⟩ := ihf.2.2 huv.1
      obtain ⟨h3, h4⟩ := ihg.2.2 huv.2
      refine ⟨?_, ?_⟩
      · have := h1.mul h3
        rw [h2, h4] at this
        exact this
      · show f.eval 0 * g.eval 0 = a * c
        rw [h2, h4]
  | @div f g a b c d u v hf hg hc ihf ihg =>
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [ihf.1, ihg.1, ihg.2.1.eventually_ne hc] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    · exact ihf.2.1.div ihg.2.1 hc
    · intro huv
      rw [Bool.or_eq_false_iff] at huv
      obtain ⟨h1, h2⟩ := ihf.2.2 huv.1
      obtain ⟨h3, h4⟩ := ihg.2.2 huv.2
      refine ⟨?_, ?_⟩
      · have := h1.div h3 (by rw [h4]; exact hc)
        rw [h2, h4] at this
        exact this
      · show f.eval 0 / g.eval 0 = a / c
        rw [h2, h4]
  | @cancel f g b d hf hg hd ihf ihg =>
    obtain ⟨h1, h2⟩ := ihf.2.2 rfl
    obtain ⟨h3, h4⟩ := ihg.2.2 rfl
    have s1 : Tendsto (fun z : ℂ => z⁻¹ * f.eval z) (𝓝[≠] 0) (𝓝 b) := by
      have := hasDerivAt_iff_tendsto_slope.1 h1
      refine this.congr fun z => ?_
      simp [slope, h2]
    have s2 : Tendsto (fun z : ℂ => z⁻¹ * g.eval z) (𝓝[≠] 0) (𝓝 d) := by
      have := hasDerivAt_iff_tendsto_slope.1 h3
      refine this.congr fun z => ?_
      simp [slope, h4]
    refine ⟨?_, ?_, fun h => absurd h (by decide)⟩
    · filter_upwards [ihf.1, ihg.1, s2.eventually_ne hd] with z h5 h6 h7
      exact ⟨h5, h6, fun h0 => h7 (by rw [h0, mul_zero])⟩
    · refine (s1.div s2 hd).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z⁻¹ ≠ 0 := inv_ne_zero hz
      show z⁻¹ * f.eval z / (z⁻¹ * g.eval z) = f.eval z / g.eval z
      rw [mul_div_mul_left _ _ hz']
  | @exp f a b u hf ihf =>
    refine ⟨ihf.1, (Complex.continuous_exp.tendsto a).comp ihf.2.1, ?_⟩
    intro hu
    obtain ⟨h1, h2⟩ := ihf.2.2 hu
    refine ⟨?_, ?_⟩
    · have := h1.cexp
      rw [h2] at this
      exact this
    · show Complex.exp (f.eval 0) = Complex.exp a
      rw [h2]
  | @log f a b u hf ha ihf =>
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [ihf.1, ihf.2.1.eventually (Complex.isOpen_slitPlane.mem_nhds ha)] with z h1 h2
      exact ⟨h1, h2⟩
    · exact (continuousAt_clog ha).tendsto.comp ihf.2.1
    · intro hu
      obtain ⟨h1, h2⟩ := ihf.2.2 hu
      refine ⟨?_, ?_⟩
      · have := h1.clog (by rw [h2]; exact ha)
        rw [h2] at this
        exact this
      · show Complex.log (f.eval 0) = Complex.log a
        rw [h2]

end OMA.S_mo_44753.Proof

theorem OMA.solution : type_of% @OMA.S_mo_44753.main := by
  intro e a b used h
  have := OMA.S_mo_44753.Proof.strong e a b used h
  exact ⟨this.1, this.2.1⟩

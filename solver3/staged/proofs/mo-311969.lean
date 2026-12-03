import OMAStatements.S_mo_311969
import Mathlib

open Filter Topology

namespace OMA.S_mo_311969.Proof

/-- The rational points of the circle. -/
def S : Set (AddCircle (1 : ℝ)) :=
  {x | ∃ q : ℚ, x = (QuotientAddGroup.mk (Rat.cast q : ℝ) : AddCircle (1 : ℝ))}

theorem S_countable : S.Countable :=
  (Set.countable_range (fun q : ℚ => (QuotientAddGroup.mk (Rat.cast q : ℝ) : AddCircle (1 : ℝ)))).mono
    (by rintro x ⟨q, h⟩; exact ⟨q, h.symm⟩)

theorem S_dense : Dense S := by
  have h1 : DenseRange (fun q : ℚ => (QuotientAddGroup.mk (Rat.cast q : ℝ) : AddCircle (1 : ℝ))) :=
    DenseRange.comp (g := fun x : ℝ => (QuotientAddGroup.mk x : AddCircle (1 : ℝ)))
      (QuotientAddGroup.mk_surjective.denseRange) Rat.denseRange_cast
      (AddCircle.continuous_mk' (1 : ℝ))
  refine h1.mono ?_
  rintro x ⟨q, h⟩
  exact ⟨q, h.symm⟩

theorem sqrt_notMem : (QuotientAddGroup.mk (Real.sqrt 2) : AddCircle (1 : ℝ)) ∉ S := by
  rintro ⟨q, hq⟩
  have h0 : ((Real.sqrt 2 - (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.2 hq
  rw [AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨n, hn⟩ := h0
  have h2 : Real.sqrt 2 = ((n + q : ℚ) : ℝ) := by
    push_cast
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  exact irrational_sqrt_two.ne_rat _ h2

end OMA.S_mo_311969.Proof

open OMA.S_mo_311969.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_311969.main := by
  change TotallyDisconnectedSpace S ∧ ¬ DiscreteTopology S ∧ ¬ CompactSpace S
  refine ⟨?_, ?_, ?_⟩
  · have hcount : Countable S := S_countable.to_subtype
    exact ⟨Set.countable_univ.isTotallyDisconnected⟩
  · intro hd
    have h0S : (0 : AddCircle (1 : ℝ)) ∈ S := ⟨0, by simp⟩
    have hopen : IsOpen ({⟨0, h0S⟩} : Set S) := isOpen_discrete _
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hopen
    have h0U : (0 : AddCircle (1 : ℝ)) ∈ U := by
      have : (⟨0, h0S⟩ : S) ∈ Subtype.val ⁻¹' U := by rw [hUeq]; rfl
      exact this
    have ht : Tendsto (fun n : ℕ => (QuotientAddGroup.mk (1 / ((n : ℝ) + 1)) : AddCircle (1 : ℝ)))
        atTop (𝓝 0) := by
      have h1 := ((AddCircle.continuous_mk' (1 : ℝ)).tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def] using h1
    obtain ⟨n, hnU, hn1⟩ := ((ht.eventually (hU.mem_nhds h0U)).and (eventually_ge_atTop 1)).exists
    have hnS : (QuotientAddGroup.mk (1 / ((n : ℝ) + 1)) : AddCircle (1 : ℝ)) ∈ S :=
      ⟨1 / ((n : ℚ) + 1), by push_cast; rfl⟩
    have hmem : (⟨_, hnS⟩ : S) ∈ Subtype.val ⁻¹' U := hnU
    rw [hUeq, Set.mem_singleton_iff, Subtype.mk.injEq] at hmem
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hIco : 1 / ((n : ℝ) + 1) ∈ Set.Ico (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_lt_one (by positivity)]
        linarith
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico hIco).1 hmem
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · intro hc
    have hcomp : IsCompact S := isCompact_iff_compactSpace.2 hc
    have hcl : closure S = S := hcomp.isClosed.closure_eq
    have huniv : S = Set.univ := by rw [← hcl]; exact S_dense.closure_eq
    exact sqrt_notMem (huniv ▸ Set.mem_univ _)

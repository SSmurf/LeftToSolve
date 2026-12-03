import OMAStatements.S_mo_315185
import Mathlib

namespace OMA.S_mo_315185.Proof

noncomputable def φ (q : ℚ) : AddCircle (1 : ℝ) := (((q : ℝ) * √2 : ℝ) : AddCircle (1 : ℝ))

theorem φ_add (a b : ℚ) : φ (a + b) = φ a + φ b := by
  unfold φ
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

noncomputable def ι : Multiplicative ℚ →* Circle where
  toFun x := AddCircle.toCircle (φ (Multiplicative.toAdd x))
  map_one' := by
    simp [φ]
  map_mul' x y := by
    rw [toAdd_mul, φ_add, AddCircle.toCircle_add]

theorem ι_inj : Function.Injective ι := by
  intro x y hxy
  have h1 : φ (Multiplicative.toAdd x) = φ (Multiplicative.toAdd y) :=
    AddCircle.injective_toCircle one_ne_zero hxy
  unfold φ at h1
  by_contra hne
  have hab : Multiplicative.toAdd x - Multiplicative.toAdd y ≠ 0 := by
    intro h
    apply hne
    exact Multiplicative.toAdd.injective (sub_eq_zero.1 h)
  generalize Multiplicative.toAdd x = a at h1 hab
  generalize Multiplicative.toAdd y = b at h1 hab
  have h2 : ((((a - b : ℚ) : ℝ) * √2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have : (((a - b : ℚ) : ℝ) * √2 : ℝ) = (a : ℝ) * √2 - (b : ℝ) * √2 := by
      push_cast
      ring
    rw [this, AddCircle.coe_sub]
    exact sub_eq_zero.2 h1
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
  have hirr : Irrational (((a - b : ℚ) : ℝ) * √2) := irrational_sqrt_two.ratCast_mul hab
  apply hirr.ne_int n
  rw [← hn]
  simp

theorem ι_dense : DenseRange ι := by
  have h1 : DenseRange (fun n : ℤ => n • ((√2 : ℝ) : AddCircle (1 : ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.2 (by simpa using irrational_sqrt_two)
  have hsurj : Function.Surjective (AddCircle.toCircle (T := (1 : ℝ))) := by
    intro z
    refine ⟨(AddCircle.homeomorphCircle one_ne_zero).symm z, ?_⟩
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    simp
  have h2 : DenseRange (fun n : ℤ => AddCircle.toCircle (n • ((√2 : ℝ) : AddCircle (1 : ℝ)))) :=
    DenseRange.comp (g := AddCircle.toCircle) hsurj.denseRange h1 AddCircle.continuous_toCircle
  refine h2.mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨Multiplicative.ofAdd (n : ℚ), ?_⟩
  show AddCircle.toCircle (φ (n : ℚ)) = _
  congr 1
  unfold φ
  rw [← AddCircle.coe_zsmul]
  congr 1
  simp

theorem notRF : ¬ Group.ResiduallyFinite (Multiplicative ℚ) := by
  intro h
  rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup] at h
  have key := h (Multiplicative.ofAdd 1) (fun H => by
    have hn : H.toSubgroup.index ≠ 0 := H.isFiniteIndex'.index_ne_zero
    have := H.isNormal'
    have hm := Subgroup.pow_index_mem H.toSubgroup
      (Multiplicative.ofAdd ((1 : ℚ) / H.toSubgroup.index))
    have e : (Multiplicative.ofAdd ((1 : ℚ) / H.toSubgroup.index)) ^ H.toSubgroup.index =
        Multiplicative.ofAdd 1 := by
      rw [← ofAdd_nsmul]
      congr 1
      rw [nsmul_eq_mul]
      field_simp
    rw [e] at hm
    exact hm)
  have : (1 : ℚ) = 0 := Multiplicative.ofAdd.injective key
  exact one_ne_zero this

end OMA.S_mo_315185.Proof

open OMA.S_mo_315185.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_315185.main := by
  exact ⟨Multiplicative ℚ, inferInstance, (show Countable ℚ from inferInstance), notRF, Circle, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, ι_inj, ι_dense⟩

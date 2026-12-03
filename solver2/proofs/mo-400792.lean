import OMAStatements.S_mo_400792
import Mathlib

namespace OMA.Aux400792

universe u

structure D (I : Type u) where
  v : I → ℚ
  s : ℤˣ

variable {I : Type u}

theorem D.ext' (x y : D I) (h1 : x.v = y.v) (h2 : x.s = y.s) : x = y := by
  cases x; cases y; simp_all

instance : Mul (D I) := ⟨fun x y => ⟨x.v + x.s • y.v, x.s * y.s⟩⟩
instance : One (D I) := ⟨⟨0, 1⟩⟩
instance : Inv (D I) := ⟨fun x => ⟨-(x.s⁻¹ • x.v), x.s⁻¹⟩⟩

theorem mul_v (x y : D I) : (x * y).v = x.v + x.s • y.v := rfl
theorem mul_s (x y : D I) : (x * y).s = x.s * y.s := rfl
theorem one_v : (1 : D I).v = 0 := rfl
theorem one_s : (1 : D I).s = 1 := rfl
theorem inv_v (x : D I) : (x⁻¹).v = -(x.s⁻¹ • x.v) := rfl
theorem inv_s (x : D I) : (x⁻¹).s = x.s⁻¹ := rfl

instance : Group (D I) :=
  Group.ofLeftAxioms
    (fun a b c => by
      apply D.ext'
      · simp only [mul_v, mul_s, smul_add, mul_smul, add_assoc]
      · simp only [mul_s, mul_assoc])
    (fun a => by
      apply D.ext'
      · simp only [mul_v, one_v, one_s, one_smul, zero_add]
      · simp only [mul_s, one_s, one_mul])
    (fun a => by
      apply D.ext'
      · simp only [mul_v, inv_v, inv_s, one_v, neg_add_cancel]
      · simp only [mul_s, inv_s, one_s, inv_mul_cancel])

def emb (I : Type u) : ULift.{u} ℤˣ →* D I where
  toFun a := ⟨0, a.down⟩
  map_one' := rfl
  map_mul' a b := by
    apply D.ext'
    · simp only [mul_v, smul_zero, add_zero]
    · rfl

theorem emb_inj (I : Type u) : Function.Injective (emb I) := by
  intro a b h
  have := congrArg D.s h
  exact ULift.ext _ _ this

theorem closure_top (I : Type u) : Subgroup.normalClosure (Set.range (emb I)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have ht : ∀ s : ℤˣ, (⟨0, s⟩ : D I) ∈ Subgroup.normalClosure (Set.range (emb I)) :=
    fun s => Subgroup.subset_normalClosure ⟨ULift.up s, rfl⟩
  have hn : (Subgroup.normalClosure (Set.range (emb I))).Normal := Subgroup.normalClosure_normal
  have hc := hn.conj_mem _ (ht (-1)) (⟨(1 / 2 : ℚ) • x.v, 1⟩ : D I)
  have h1 := Subgroup.mul_mem _ (Subgroup.mul_mem _ hc (ht (-1))) (ht x.s)
  convert h1 using 1
  apply D.ext'
  · simp only [mul_v, mul_s, inv_v, inv_s, inv_one, one_smul, smul_zero, add_zero, mul_one,
      Units.neg_smul, smul_neg, neg_neg, one_mul]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [mul_s, inv_s, inv_one, mul_one, one_mul, neg_mul_neg]

theorem card_le (κ : Cardinal.{u}) : κ ≤ Cardinal.mk (D κ.out) := by
  classical
  conv_lhs => rw [← Cardinal.mk_out κ]
  refine Cardinal.mk_le_of_injective (f := fun i : κ.out => (⟨fun k => if k = i then 1 else 0, 1⟩ : D κ.out)) ?_
  intro i j h
  have h1 := congrFun (congrArg D.v h) i
  simp only [if_true] at h1
  by_contra hij
  rw [if_neg hij] at h1
  exact one_ne_zero h1

end OMA.Aux400792

open OMA.Aux400792 in
theorem OMA.solution : type_of% @OMA.S_mo_400792.main := by
  constructor
  · refine ⟨PUnit, inferInstance, 1, ?_⟩
    intro N _ f _ hcl
    have hr : Set.range f ⊆ ((⊥ : Subgroup N) : Set N) := by
      rintro _ ⟨x, rfl⟩
      have : x = 1 := Subsingleton.elim _ _
      rw [this, map_one]
      exact Subgroup.one_mem _
    have hle := Subgroup.normalClosure_le_normal hr
    rw [hcl] at hle
    have hsub : Subsingleton N := by
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊥ : Subgroup N) := hle (Subgroup.mem_top a)
      have hb : b ∈ (⊥ : Subgroup N) := hle (Subgroup.mem_top b)
      rw [Subgroup.mem_bot] at ha hb
      rw [ha, hb]
    exact Cardinal.le_one_iff_subsingleton.2 hsub
  · refine ⟨ULift ℤˣ, inferInstance, ?_⟩
    intro κ
    exact ⟨D κ.out, inferInstance, emb κ.out, emb_inj _, closure_top _, card_le κ⟩

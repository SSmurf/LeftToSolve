import OMAStatements.S_mo_96177

namespace P96177

open OMA.S_mo_96177

theorem fs (k : Type) [Field k] : Algebra.FormallySmooth k (Overlap k) := by
  have : Algebra.FormallySmooth (Plane k) (Overlap k) :=
    Algebra.FormallySmooth.of_isLocalization (Submonoid.powers (MvPolynomial.X 0))
  exact Algebra.FormallySmooth.comp k (Plane k) (Overlap k)

theorem localLift (k : Type) [Field k] : LocalLift.{0,0} k := by
  have := fs k
  intro B _ _ π ι hπ hι hker hmul
  have hpi1 : π (ι 1) = 0 := (hker (ι 1)).2 ⟨1, rfl⟩
  have hk2 : IsNilpotent (RingHom.ker (π : B →+* Overlap k)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro r hr s hs
    rw [RingHom.mem_ker, AlgHom.coe_toRingHom] at hr hs
    obtain ⟨a, rfl⟩ := (hker r).1 hr
    rw [Ideal.mem_bot, mul_comm, hmul, hs, zero_mul, map_zero]
  let σ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k (Overlap k)) π hπ hk2
  have hσ : ∀ x, π (σ x) = x := fun x =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k (Overlap k)) π hπ hk2 x
  have hsq : ι 1 * ι 1 = 0 := by rw [hmul, hpi1, zero_mul, map_zero]
  let e0 : DualNumber (Overlap k) →ₐ[k] B :=
    DualNumber.lift ⟨(σ, ι 1), hsq, fun a => Commute.all _ _⟩
  have he0 : ∀ x : DualNumber (Overlap k), e0 x = σ x.fst + ι x.snd := by
    intro x
    rw [DualNumber.lift_apply_apply]
    simp only
    rw [hmul, hσ, mul_one]
  have hpe : ∀ x : DualNumber (Overlap k), π (e0 x) = x.fst := by
    intro x
    rw [he0, map_add, hσ, (hker _).2 ⟨_, rfl⟩, add_zero]
  have hinj : Function.Injective e0 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : x.fst = 0 := by rw [← hpe x, hx, map_zero]
    rw [he0, h1, map_zero, zero_add] at hx
    have h2 : x.snd = 0 := hι (by rw [hx, map_zero])
    exact TrivSqZeroExt.ext h1 h2
  have hsurj : Function.Surjective e0 := by
    intro b
    have h0 : π (b - σ (π b)) = 0 := by rw [map_sub, hσ, sub_self]
    obtain ⟨c, hc⟩ := (hker _).1 h0
    refine ⟨TrivSqZeroExt.inl (π b) + TrivSqZeroExt.inr c, ?_⟩
    rw [he0, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add, hc]
    abel
  let e := AlgEquiv.ofBijective e0 ⟨hinj, hsurj⟩
  have hunit : IsUnit (ratio k) := IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 0)
  refine ⟨e, fun x => hpe x, fun a => ?_, ?_, ?_⟩
  · show e0 _ = _
    rw [he0, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero, zero_add]
  · show IsUnit (e0 _)
    rw [he0, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, map_zero, add_zero]
    exact hunit.map σ
  · show π (e0 _) = _
    rw [hpe, TrivSqZeroExt.fst_inl]

theorem fst_mul' {R : Type*} [CommRing R] (x y : DualNumber R) : (x * y).fst = x.fst * y.fst := rfl

theorem snd_mul' {R : Type*} [CommRing R] (x y : DualNumber R) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := by
  rw [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul]

theorem c1f {k : Type} [Field k] (a b : ℤ) :
    (chartOne a b : DualNumber (Torus k)).fst = mon a b := rfl

theorem c1s {k : Type} [Field k] (a b : ℤ) :
    (chartOne a b : DualNumber (Torus k)).snd = AddMonoidAlgebra.single (a-1,b-1) (b : k) := rfl

theorem c2f {k : Type} [Field k] (a b : ℤ) :
    (chartTwo a b : DualNumber (Torus k)).fst = mon a b := rfl

theorem c2s {k : Type} [Field k] (a b : ℤ) :
    (chartTwo a b : DualNumber (Torus k)).snd = AddMonoidAlgebra.single (a-1,b-1) (-(a : k)) := rfl

theorem prod_fst (k : Type) [Field k] : (liftingProduct k).fst = 1 := by
  rw [liftingProduct, multiplyLifts, multiplyLifts, fst_mul', fst_mul', TrivSqZeroExt.fst_inl, c1f,
    c2f, mon, mon, mon, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
  show _ = AddMonoidAlgebra.single (0 : ℤ × ℤ) (1 : k)
  congr 1
  simp

theorem prod_snd (k : Type) [Field k] : (liftingProduct k).snd = mon (-1) (-1) := by
  rw [liftingProduct, multiplyLifts, multiplyLifts, snd_mul', fst_mul', snd_mul',
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, c1f, c1s, c2f, c2s]
  simp only [mon, Int.cast_zero, neg_zero, AddMonoidAlgebra.single_zero, mul_zero, zero_mul,
    add_zero, zero_add, Int.cast_one, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1

theorem not_bdry (k : Type) [Field k] : ¬ IsCechBoundary (mon (-1) (-1) : Torus k) := by
  rintro ⟨f, g, h, hf, hg, hh, hs⟩
  have := congrArg (fun p : Torus k => p.coeff (-1, -1)) hs
  simp only [mon, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at this
  rw [hf (-1) (-1) (by norm_num), hg (-1) (-1) (by norm_num), hh (-1) (-1) (by norm_num)] at this
  simp at this

theorem bdry_iff (k : Type) [Field k] (m : ℤ) :
    IsCechBoundary (m • (mon (-1) (-1) : Torus k)) ↔ (m : k) = 0 := by
  have hsm : m • (mon (-1) (-1) : Torus k) = AddMonoidAlgebra.single (-1, -1) (m : k) := by
    rw [mon, AddMonoidAlgebra.smul_single, zsmul_eq_mul, mul_one]
  rw [hsm]
  constructor
  · rintro ⟨f, g, h, hf, hg, hh, hs⟩
    have := congrArg (fun p : Torus k => p.coeff (-1, -1)) hs
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at this
    rw [hf (-1) (-1) (by norm_num), hg (-1) (-1) (by norm_num), hh (-1) (-1) (by norm_num)] at this
    simpa using this
  · intro hm
    refine ⟨0, 0, 0, fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ _ => by simp, ?_⟩
    rw [hm, AddMonoidAlgebra.single_zero, add_zero, add_zero]

end P96177

theorem OMA.solution : type_of% @OMA.S_mo_96177.main := by
  intro k _
  refine ⟨P96177.localLift k, P96177.prod_fst k, P96177.prod_snd k, ?_, ?_⟩
  · rw [P96177.prod_snd]
    exact P96177.not_bdry k
  · intro m
    rw [P96177.prod_snd]
    exact P96177.bdry_iff k m

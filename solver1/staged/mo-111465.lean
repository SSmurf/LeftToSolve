import OMAStatements.S_mo_111465

namespace P111465

abbrev G := Multiplicative (ZMod 3)
abbrev A := MonoidAlgebra ℚ G

lemma g_pow (g : G) : g ^ 3 = 1 := by
  revert g; decide

lemma of_pow (g : G) : (MonoidAlgebra.of ℚ G g) ^ 3 = 1 := by
  rw [← map_pow, g_pow, map_one]

lemma D_of (g : G) : KaehlerDifferential.D ℚ A (MonoidAlgebra.of ℚ G g) = 0 := by
  set y := MonoidAlgebra.of ℚ G g with hy
  have hy3 : y ^ 3 = 1 := of_pow g
  have hm : y * y ^ (3 - 1) = 1 := by
    show y * y ^ 2 = 1
    rw [← hy3]; ring
  set D := KaehlerDifferential.D ℚ A
  have h1 : D (y ^ 3) = 0 := by rw [hy3]; exact D.map_one_eq_zero
  rw [Derivation.leibniz_pow] at h1
  have h2 : y • ((3:ℕ) • y ^ (3 - 1) • D y) = (3:ℕ) • D y := by
    rw [smul_comm, smul_smul, hm, one_smul]
  rw [h1, smul_zero] at h2
  have h3 : (3 : ℕ) • D y = 0 := h2.symm
  have h4 : D y = (3:ℚ)⁻¹ • ((3:ℕ) • D y) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    norm_num
  rw [h4, h3, smul_zero]

lemma D_zero (a : A) : KaehlerDifferential.D ℚ A a = 0 := by
  induction a using MonoidAlgebra.induction_on with
  | of g => exact D_of g
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x hx => rw [Derivation.map_smul, hx, smul_zero]

instance unram : Algebra.FormallyUnramified ℚ A := by
  refine ⟨⟨fun a b => ?_⟩⟩
  have htop := KaehlerDifferential.span_range_derivation ℚ A
  have hbot : Submodule.span A (Set.range (KaehlerDifferential.D ℚ A)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨c, rfl⟩
    exact D_zero c
  rw [hbot] at htop
  have ha : a ∈ (⊥ : Submodule A Ω[A⁄ℚ]) := by rw [htop]; exact Submodule.mem_top
  have hb : b ∈ (⊥ : Submodule A Ω[A⁄ℚ]) := by rw [htop]; exact Submodule.mem_top
  rw [Submodule.mem_bot] at ha hb
  rw [ha, hb]

instance fet : Algebra.FormallyEtale ℚ A :=
  Algebra.FormallyEtale.of_formallyUnramified_of_field ℚ A

instance et : Algebra.Etale ℚ A where
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance

noncomputable def x : A := MonoidAlgebra.of ℚ G (Multiplicative.ofAdd 1)

lemma x_pow : x ^ 3 = 1 := of_pow _

lemma x_ne : x ≠ 1 := by
  intro h
  rw [x, ← map_one (MonoidAlgebra.of ℚ G)] at h
  have h2 := MonoidAlgebra.of_injective h
  exact absurd h2 (by decide)

lemma cube (t : ℚ) (h : t ^ 3 = 1) : t = 1 := by
  have h1 : (t - 1) * (t ^ 2 + t + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · linarith
  · nlinarith [sq_nonneg (t + 1/2)]

lemma not_split (n : ℕ) : ¬ Nonempty (A ≃ₐ[ℚ] (Fin n → ℚ)) := by
  rintro ⟨e⟩
  have h : (e x) ^ 3 = 1 := by rw [← map_pow, x_pow, map_one]
  have h1 : e x = 1 := by
    funext i
    have hi : (e x i) ^ 3 = 1 := by
      have := congrFun h i
      rwa [Pi.pow_apply, Pi.one_apply] at this
    rw [Pi.one_apply]
    exact cube _ hi
  apply x_ne
  apply e.injective
  rw [h1, map_one]

end P111465

/-- The group algebra of the cyclic group of order 3 over the rationals is a finite étale
Hopf algebra (its Kähler differentials vanish since every group element is a cube root
of 1), but it is not split: a split algebra has no cube root of 1 other than 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_111465.main :=
  ⟨ℚ, inferInstance, P111465.A, inferInstance, inferInstance,
    inferInstance, P111465.et, P111465.not_split⟩

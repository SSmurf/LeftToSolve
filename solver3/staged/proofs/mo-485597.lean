import OMAStatements.S_mo_485597
import Mathlib

namespace OMA.S_mo_485597.Proof

open OMA.S_mo_485597

theorem scal {k A : Type} [Field k] [CommRing A] [Algebra k A] (c : k) (x : A)
    (h : algebraMap k A c * x = 0) (hx : x ≠ 0) : c = 0 := by
  by_contra hc
  apply hx
  have : algebraMap k A c⁻¹ * (algebraMap k A c * x) = x := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [← this, h, mul_zero]

theorem gen_pow : ∀ m : G, ∃ k : Fin 4, m = (Multiplicative.ofAdd (1 : ZMod 4)) ^ (k : ℕ) := by
  decide

theorem g4 : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 := by decide

theorem g2 : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ≠ 1 := by decide

/-! ### The complex group algebra -/

noncomputable abbrev cC : ℂ →+* MonoidAlgebra ℂ G := algebraMap ℂ (MonoidAlgebra ℂ G)

noncomputable def gC : MonoidAlgebra ℂ G := MonoidAlgebra.of ℂ G (Multiplicative.ofAdd 1)

noncomputable def eC : MonoidAlgebra ℂ G :=
  cC (1 / 4) * (1 + cC (-Complex.I) * gC + (cC (-Complex.I) * gC) ^ 2 + (cC (-Complex.I) * gC) ^ 3)

theorem gC4 : gC ^ 4 = 1 := by
  rw [gC, ← map_pow, g4, map_one]

theorem gC2 : 1 - gC ^ 2 ≠ 0 := by
  intro h
  have h1 : gC ^ 2 = MonoidAlgebra.of ℂ G 1 := by
    rw [map_one]
    exact (sub_eq_zero.1 h).symm
  rw [gC, ← map_pow] at h1
  exact g2 (MonoidAlgebra.of_injective h1)

theorem hI : cC (-Complex.I) * cC (-Complex.I) = -1 := by
  rw [← map_mul]
  have : (-Complex.I) * (-Complex.I) = -1 := by simp
  rw [this, map_neg, map_one]

theorem h4 : 4 * cC (1 / 4) = 1 := by
  have : (4 : MonoidAlgebra ℂ G) = cC 4 := (map_ofNat cC 4).symm
  rw [this, ← map_mul, show (4 : ℂ) * (1 / 4) = 1 by norm_num, map_one]

theorem h2 : 2 * cC (1 / 2) = 1 := by
  have : (2 : MonoidAlgebra ℂ G) = cC 2 := (map_ofNat cC 2).symm
  rw [this, ← map_mul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, map_one]

theorem v4 : (cC (-Complex.I) * gC) ^ 4 = 1 := by
  linear_combination (cC (-Complex.I)) ^ 4 * gC4 +
    (cC (-Complex.I) * cC (-Complex.I) - 1) * hI

theorem eC_idem : eC * eC = eC := by
  unfold eC
  linear_combination
    (cC (1 / 4) * (1 + cC (-Complex.I) * gC + (cC (-Complex.I) * gC) ^ 2 +
      (cC (-Complex.I) * gC) ^ 3)) * h4 +
    (cC (1 / 4)) ^ 2 * (3 + 2 * (cC (-Complex.I) * gC) + (cC (-Complex.I) * gC) ^ 2) * v4

theorem v_eC : (cC (-Complex.I) * gC) * eC = eC := by
  unfold eC
  linear_combination cC (1 / 4) * v4

theorem g_eC : gC * eC = cC Complex.I * eC := by
  have h1 : cC Complex.I = -cC (-Complex.I) := by
    rw [map_neg, neg_neg]
  rw [h1]
  linear_combination (-cC (-Complex.I)) * v_eC + gC * eC * hI

theorem gpow_eC (k : ℕ) : gC ^ k * eC = cC (Complex.I ^ k) * eC := by
  induction k with
  | zero => rw [pow_zero, pow_zero, map_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, map_mul]
    linear_combination cC Complex.I * ih + gC ^ k * g_eC

theorem gen_eC (x : MonoidAlgebra ℂ G) : ∃ c : ℂ, x * eC = cC c * eC := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    obtain ⟨k, hk⟩ := gen_pow m
    refine ⟨Complex.I ^ (k : ℕ), ?_⟩
    rw [hk, map_pow]
    exact gpow_eC k
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨c + d, ?_⟩
    rw [map_add]
    linear_combination hc + hd
  | smul r x hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨r * c, ?_⟩
    rw [smul_mul_assoc, Algebra.smul_def, hc, map_mul]
    ring

theorem bar_c (c : ℂ) : bar (cC c) = cC ((starRingEnd ℂ) c) := by
  unfold bar
  simp

theorem bar_g : bar gC = gC := by
  unfold bar gC
  simp

theorem bar_eC : bar eC = cC (1 / 4) *
    (1 - cC (-Complex.I) * gC + (cC (-Complex.I) * gC) ^ 2 - (cC (-Complex.I) * gC) ^ 3) := by
  have hb : ∀ x y, bar (x * y) = bar x * bar y := fun x y => map_mul _ x y
  have ha : ∀ x y, bar (x + y) = bar x + bar y := fun x y => map_add _ x y
  have hp : ∀ x (n : ℕ), bar (x ^ n) = bar x ^ n := fun x n => map_pow _ x n
  have h1 : bar 1 = 1 := map_one _
  have e1 : bar (cC (1 / 4)) = cC (1 / 4) := by
    rw [bar_c, map_div₀, map_one, map_ofNat]
  have e2 : bar (cC (-Complex.I)) = -cC (-Complex.I) := by
    have : (starRingEnd ℂ) (-Complex.I) = -(-Complex.I) := by rw [map_neg, Complex.conj_I]
    rw [bar_c, this, map_neg]
  unfold eC
  rw [hb, ha, ha, ha, hp, hp, hb, h1, e1, e2, bar_g]
  ring

theorem sum_eq : 2 * (eC + bar eC) = 1 - gC ^ 2 := by
  rw [bar_eC]
  unfold eC
  linear_combination (1 + cC (-Complex.I) * cC (-Complex.I) * gC ^ 2) * h4 + gC ^ 2 * hI

theorem eC_ne : eC ≠ 0 := by
  intro h
  apply gC2
  rw [← sum_eq, h]
  unfold bar
  rw [map_zero, add_zero, mul_zero]

theorem eC_prim : IsPrimitiveIdempotent eC := by
  refine ⟨eC_idem, eC_ne, ?_⟩
  intro a b ha _ hab _ hsum
  obtain ⟨c, hc⟩ := gen_eC a
  have ha' : a = cC c * eC := by
    rw [← hc, ← hsum, mul_add, hab, add_zero, ha.eq]
  have haa : cC c * eC * (cC c * eC) = cC c * eC := by
    rw [← ha']
    exact ha.eq
  have h0 : cC (c * c - c) * eC = 0 := by
    rw [map_sub, map_mul]
    linear_combination haa - cC c * cC c * eC_idem
  have hc0 : c * c - c = 0 := scal _ _ h0 eC_ne
  have hc1 : c * (c - 1) = 0 := by
    rw [← hc0]
    ring
  rcases mul_eq_zero.1 hc1 with h | h
  · left
    rw [ha', h, map_zero, zero_mul]
  · right
    have : c = 1 := sub_eq_zero.1 h
    rw [this, map_one, one_mul] at ha'
    rw [ha'] at hsum
    exact add_eq_left.1 hsum

theorem not_idem : ¬ IsIdempotentElem ((1 / 2 : ℂ) • (eC + bar eC)) := by
  intro hid
  have hid' := hid.eq
  have hX4 : 4 * ((1 / 2 : ℂ) • (eC + bar eC)) = 1 - gC ^ 2 := by
    rw [Algebra.smul_def]
    linear_combination (2 * (eC + bar eC)) * h2 + sum_eq
  have h2D : 2 * (1 - gC ^ 2) = 0 := by
    linear_combination (-16) * hid' +
      ((1 - gC ^ 2) + 4 * ((1 / 2 : ℂ) • (eC + bar eC)) - 4) * hX4 + gC4
  apply gC2
  linear_combination cC (1 / 2) * h2D - (1 - gC ^ 2) * h2

/-! ### The real group algebra -/

noncomputable abbrev cR : ℝ →+* MonoidAlgebra ℝ G := algebraMap ℝ (MonoidAlgebra ℝ G)

noncomputable def gR : MonoidAlgebra ℝ G := MonoidAlgebra.of ℝ G (Multiplicative.ofAdd 1)

noncomputable def ER : MonoidAlgebra ℝ G := cR (1 / 2) * (1 - gR ^ 2)

theorem gR4 : gR ^ 4 = 1 := by
  rw [gR, ← map_pow, g4, map_one]

theorem gR2 : 1 - gR ^ 2 ≠ 0 := by
  intro h
  have h1 : gR ^ 2 = MonoidAlgebra.of ℝ G 1 := by
    rw [map_one]
    exact (sub_eq_zero.1 h).symm
  rw [gR, ← map_pow] at h1
  exact g2 (MonoidAlgebra.of_injective h1)

theorem h2R : 2 * cR (1 / 2) = 1 := by
  have : (2 : MonoidAlgebra ℝ G) = cR 2 := (map_ofNat cR 2).symm
  rw [this, ← map_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, map_one]

theorem ER_idem : ER * ER = ER := by
  unfold ER
  linear_combination cR (1 / 2) * (1 - gR ^ 2) * h2R + (cR (1 / 2)) ^ 2 * gR4

theorem ER_ne : ER ≠ 0 := by
  intro h
  apply gR2
  have : 2 * ER = 1 - gR ^ 2 := by
    unfold ER
    linear_combination (1 - gR ^ 2) * h2R
  rw [← this, h, mul_zero]

theorem g2_ER : gR ^ 2 * ER = -ER := by
  unfold ER
  linear_combination (-cR (1 / 2)) * gR4

theorem gpow_ER (k : ℕ) : ∃ α β : ℝ, gR ^ k * ER = (cR α + cR β * gR) * ER := by
  induction k with
  | zero => exact ⟨1, 0, by rw [pow_zero, map_one, map_zero, zero_mul, add_zero]⟩
  | succ k ih =>
    obtain ⟨α, β, h⟩ := ih
    refine ⟨-β, α, ?_⟩
    rw [map_neg, pow_succ]
    linear_combination gR * h + cR β * g2_ER

theorem gen_ER (x : MonoidAlgebra ℝ G) :
    ∃ α β : ℝ, x * ER = (cR α + cR β * gR) * ER := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    obtain ⟨k, hk⟩ := gen_pow m
    rw [hk, map_pow]
    exact gpow_ER k
  | add x y hx hy =>
    obtain ⟨a, b, h1⟩ := hx
    obtain ⟨c, d, h2⟩ := hy
    refine ⟨a + c, b + d, ?_⟩
    rw [map_add, map_add]
    linear_combination h1 + h2
  | smul r x hx =>
    obtain ⟨a, b, h1⟩ := hx
    refine ⟨r * a, r * b, ?_⟩
    rw [smul_mul_assoc, Algebra.smul_def, h1, map_mul, map_mul]
    ring

theorem ER_prim : IsPrimitiveIdempotent ER := by
  refine ⟨ER_idem, ER_ne, ?_⟩
  intro a b ha hb hab hba hsum
  obtain ⟨α, β, h1⟩ := gen_ER a
  obtain ⟨γ, δ, h2⟩ := gen_ER b
  have ha' : a = (cR α + cR β * gR) * ER := by
    rw [← h1, ← hsum, mul_add, hab, add_zero, ha.eq]
  have hb' : b = (cR γ + cR δ * gR) * ER := by
    rw [← h2, ← hsum, mul_add, hba, zero_add, hb.eq]
  have hab' : (cR α + cR β * gR) * ER * ((cR γ + cR δ * gR) * ER) = 0 := by
    rw [← ha', ← hb']
    exact hab
  have h0 : cR ((α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2)) * ER = 0 := by
    rw [map_mul, map_add, map_add, map_pow, map_pow, map_pow, map_pow]
    linear_combination (cR α - cR β * gR) * (cR γ - cR δ * gR) * hab' -
      (cR α ^ 2 - cR β ^ 2 * gR ^ 2) * (cR γ ^ 2 - cR δ ^ 2 * gR ^ 2) * ER_idem +
      ((cR α ^ 2 + cR β ^ 2) * cR δ ^ 2 + cR β ^ 2 * (cR γ ^ 2 - cR δ ^ 2 * gR ^ 2)) * g2_ER
  have hz : (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2) = 0 := scal _ _ h0 ER_ne
  rcases mul_eq_zero.1 hz with h | h
  · left
    have hα : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hβ : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    rw [ha', hα, hβ, map_zero, zero_mul, add_zero, zero_mul]
  · right
    have hγ : γ = 0 := by nlinarith [sq_nonneg γ, sq_nonneg δ]
    have hδ : δ = 0 := by nlinarith [sq_nonneg γ, sq_nonneg δ]
    rw [hb', hγ, hδ, map_zero, zero_mul, add_zero, zero_mul]

theorem map_ER : MonoidAlgebra.mapRingHom G Complex.ofRealHom ER = eC + bar eC := by
  have e1 : MonoidAlgebra.mapRingHom G Complex.ofRealHom (cR (1 / 2)) = cC (1 / 2) := by
    simp
  have e2 : MonoidAlgebra.mapRingHom G Complex.ofRealHom gR = gC := by
    unfold gR gC
    simp
  unfold ER
  rw [map_mul, map_sub, map_pow, map_one, e1, e2]
  linear_combination (-cC (1 / 2)) * sum_eq + (eC + bar eC) * h2

end OMA.S_mo_485597.Proof

open OMA.S_mo_485597 OMA.S_mo_485597.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_485597.main :=
  ⟨eC, eC_prim, not_idem, ER, ER_prim, map_ER⟩

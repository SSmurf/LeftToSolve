import OMAStatements.S_mo_412168
import Mathlib

namespace OMA.Aux412168

noncomputable def T (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (3 * n + k) / ((3 * n + k).factorial : ℂ)

lemma summ (k : ℕ) (z : ℂ) :
    Summable (fun n : ℕ => z ^ (3 * n + k) / ((3 * n + k).factorial : ℂ)) := by
  have h := NormedSpace.expSeries_div_summable (𝔸 := ℂ) z
  have hinj : Function.Injective (fun n : ℕ => 3 * n + k) := by
    intro a b hab
    have : 3 * a + k = 3 * b + k := hab
    omega
  exact h.comp_injective hinj

lemma pw (c z : ℂ) (hc : c ^ 3 = 1) (q k : ℕ) :
    (c * z) ^ (q * 3 + k) = c ^ k * z ^ (3 * q + k) := by
  rw [mul_pow, pow_add c, pow_mul' c, hc, one_pow, one_mul, mul_comm q 3]

lemma exp_split (c z : ℂ) (hc : c ^ 3 = 1) :
    Complex.exp (c * z) = T 0 z + c * T 1 z + c ^ 2 * T 2 z := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (c * z)
  rw [← Complex.exp_eq_exp_ℂ] at h
  replace h := (Nat.divModEquiv 3).symm.hasSum_iff.mpr h
  have hf : ∀ q : ℕ, HasSum
      (fun r : Fin 3 => (c * z) ^ (q * 3 + (r : ℕ)) / ((q * 3 + (r : ℕ)).factorial : ℂ))
      (z ^ (3 * q + 0) / ((3 * q + 0).factorial : ℂ) +
        c * (z ^ (3 * q + 1) / ((3 * q + 1).factorial : ℂ)) +
        c ^ 2 * (z ^ (3 * q + 2) / ((3 * q + 2).factorial : ℂ))) := by
    intro q
    convert hasSum_fintype
      (fun r : Fin 3 => (c * z) ^ (q * 3 + (r : ℕ)) / ((q * 3 + (r : ℕ)).factorial : ℂ)) using 1
    rw [Fin.sum_univ_three]
    have e0 : ((0 : Fin 3) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 3) : ℕ) = 1 := rfl
    have e2 : ((2 : Fin 3) : ℕ) = 2 := rfl
    rw [e0, e1, e2, pw c z hc, pw c z hc, pw c z hc, mul_comm q 3]
    ring
  have h2 := h.prod_fiberwise hf
  have h3 := ((summ 0 z).hasSum.add ((summ 1 z).hasSum.mul_left c)).add
    ((summ 2 z).hasSum.mul_left (c ^ 2))
  exact h2.unique h3

lemma step (c A0 A1 A2 B0 B1 B2 C0 C1 C2 : ℂ) (hc : c ^ 3 = 1)
    (E : C0 + c * C1 + c ^ 2 * C2 =
      (A0 + c * A1 + c ^ 2 * A2) * (B0 + c * B1 + c ^ 2 * B2)) :
    (C0 - (A0 * B0 + A2 * B1 + A1 * B2)) + c * (C1 - (A1 * B0 + A0 * B1 + A2 * B2)) +
      c ^ 2 * (C2 - (A2 * B0 + A1 * B1 + A0 * B2)) = 0 := by
  linear_combination E + ((A1 * B2 + A2 * B1) + c * A2 * B2) * hc

lemma solve (w D0 D1 D2 : ℂ) (hw : w ^ 2 + w + 1 = 0)
    (E1 : D0 + 1 * D1 + 1 ^ 2 * D2 = 0)
    (E2 : D0 + w * D1 + w ^ 2 * D2 = 0)
    (E3 : D0 + w ^ 2 * D1 + (w ^ 2) ^ 2 * D2 = 0) : D0 = 0 ∧ D1 = 0 ∧ D2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (1 / 3) * (E1 + E2 + E3) - (1 / 3) * D1 * hw
      - (1 / 3) * D2 * (w ^ 2 - w + 1) * hw
  · linear_combination (1 / 3) * (E1 + w ^ 2 * E2 + w * E3) - (1 / 3) * D0 * hw
      - (2 / 3) * (w - 1) * D1 * hw - (1 / 3) * D2 * (w ^ 3 - w + 1) * hw
  · linear_combination (1 / 3) * (E1 + w * E2 + w ^ 2 * E3) - (1 / 3) * D0 * hw
      - (1 / 3) * D1 * (w ^ 2 - w + 1) * hw
      - (1 / 3) * D2 * ((w - 1) + (w ^ 3 + 1) * (w - 1)) * hw

lemma main' (x y : ℂ) :
    T 0 (x + y) = T 0 x * T 0 y + T 2 x * T 1 y + T 1 x * T 2 y ∧
    T 1 (x + y) = T 1 x * T 0 y + T 0 x * T 1 y + T 2 x * T 2 y ∧
    T 2 (x + y) = T 2 x * T 0 y + T 1 x * T 1 y + T 0 x * T 2 y := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 + w + 1 = 0 := by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    refine ⟨(-1 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2, ?_⟩
    linear_combination (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4) * h3
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw6 : (w ^ 2) ^ 3 = 1 := by rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hw3, one_pow]
  have E : ∀ c : ℂ, c ^ 3 = 1 →
      (T 0 (x + y) - (T 0 x * T 0 y + T 2 x * T 1 y + T 1 x * T 2 y)) +
      c * (T 1 (x + y) - (T 1 x * T 0 y + T 0 x * T 1 y + T 2 x * T 2 y)) +
      c ^ 2 * (T 2 (x + y) - (T 2 x * T 0 y + T 1 x * T 1 y + T 0 x * T 2 y)) = 0 := by
    intro c hc
    apply step c _ _ _ _ _ _ _ _ _ hc
    rw [← exp_split c (x + y) hc, ← exp_split c x hc, ← exp_split c y hc, mul_add,
      Complex.exp_add]
  obtain ⟨h0, h1, h2⟩ := solve w _ _ _ hw (E 1 (one_pow 3)) (E w hw3) (E (w ^ 2) hw6)
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

end OMA.Aux412168

open OMA.Aux412168 in
theorem OMA.solution : type_of% @OMA.S_mo_412168.main := by
  intro x y
  exact main' x y

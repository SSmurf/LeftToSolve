import OMAStatements.S_mo_300154
import Mathlib

namespace OMA.Aux300154

open OMA.S_mo_300154 Matrix
open scoped ComplexOrder

abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ

def E1 : M4 := !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

def E2 : M4 := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]

def A : Fin 2 → M4 := ![E1, E2]

def a : Fin 2 → ℝ := fun _ => 1

lemma Cmat_eq (s : ℝ) : Cmat 4 1 0 s =
    !![1, 0, 0, 0; 0, 0, -Complex.I * ((s : ℂ) / 2), 0; 0, Complex.I * ((s : ℂ) / 2), 0, 0;
      0, 0, 0, ((s ^ 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Cmat]

lemma tr_C (s : ℝ) (X : M4) : (Cmat 4 1 0 s * X).trace =
    X 0 0 + (-Complex.I * ((s : ℂ) / 2)) * X 2 1 + (Complex.I * ((s : ℂ) / 2)) * X 1 2
      + ((s ^ 2 : ℝ) : ℂ) * X 3 3 := by
  rw [Cmat_eq]
  simp [Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

lemma tr_re (s : ℝ) (X : M4) : (Cmat 4 1 0 s * X).trace.re =
    (X 0 0).re + (s / 2) * ((X 2 1).im - (X 1 2).im) + s ^ 2 * (X 3 3).re := by
  rw [tr_C]
  have h2 : ((s : ℂ) / 2) = ((s / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h2]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma tr_E1 (X : M4) : (E1 * X).trace = X 1 1 := by
  simp [E1, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

lemma tr_E2 (X : M4) : (E2 * X).trace = X 2 2 := by
  simp [E2, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

lemma herm (k : Fin 2) : (A k).IsHermitian := by
  fin_cases k
  · change E1ᴴ = E1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E1, Matrix.conjTranspose_apply]
  · change E2ᴴ = E2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E2, Matrix.conjTranspose_apply]

lemma feas_iff (X : M4) : Feasible A a X ↔ X.PosSemidef ∧ X 1 1 = 1 ∧ X 2 2 = 1 := by
  unfold Feasible
  constructor
  · rintro ⟨h, h2⟩
    have h0 := h2 0
    have h1 := h2 1
    change (E1 * X).trace = ((1 : ℝ) : ℂ) at h0
    change (E2 * X).trace = ((1 : ℝ) : ℂ) at h1
    rw [tr_E1, Complex.ofReal_one] at h0
    rw [tr_E2, Complex.ofReal_one] at h1
    exact ⟨h, h0, h1⟩
  · rintro ⟨h, h0, h1⟩
    refine ⟨h, fun k => ?_⟩
    fin_cases k
    · change (E1 * X).trace = ((1 : ℝ) : ℂ)
      rw [tr_E1, h0, Complex.ofReal_one]
    · change (E2 * X).trace = ((1 : ℝ) : ℂ)
      rw [tr_E2, h1, Complex.ofReal_one]

lemma w_bounds (X : M4) (hX : X.PosSemidef) (h1 : X 1 1 = 1) (h2 : X 2 2 = 1) :
    -2 ≤ (X 2 1).im - (X 1 2).im ∧ (X 2 1).im - (X 1 2).im ≤ 2 := by
  have q : ∀ z : ℂ, star ![0, 1, z, 0] ⬝ᵥ (X *ᵥ ![0, 1, z, 0]) =
      X 1 1 + z * X 1 2 + star z * X 2 1 + star z * z * X 2 2 := by
    intro z
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    ring
  have p1 := hX.dotProduct_mulVec_nonneg ![0, 1, Complex.I, 0]
  have p2 := hX.dotProduct_mulVec_nonneg ![0, 1, -Complex.I, 0]
  rw [q, h1, h2] at p1 p2
  have r1 := (Complex.le_def.1 p1).1
  have r2 := (Complex.le_def.1 p2).1
  simp at r1 r2
  constructor <;> linarith

/-- The column `(0, 1, -e i, 0)`. -/
noncomputable def col (e : ℝ) : Matrix (Fin 4) (Fin 1) ℂ :=
  Matrix.of fun i _ => (![0, 1, -(e : ℂ) * Complex.I, 0] : Fin 4 → ℂ) i

noncomputable def W (e : ℝ) : M4 := col e * (col e)ᴴ

lemma W_psd (e : ℝ) : (W e).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _

lemma W_apply (e : ℝ) (i j : Fin 4) :
    W e i j = (![0, 1, -(e : ℂ) * Complex.I, 0] : Fin 4 → ℂ) i *
      star ((![0, 1, -(e : ℂ) * Complex.I, 0] : Fin 4 → ℂ) j) := by
  simp [W, col, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma least (s : ℝ) :
    IsLeast {r : ℝ | ∃ X, Feasible A a X ∧ (Cmat 4 1 0 s * X).trace.re = r} (-|s|) := by
  constructor
  · have hW : ∀ e : ℝ, e ^ 2 = 1 →
        Feasible A a (W e) ∧ (Cmat 4 1 0 s * W e).trace.re = -(s * e) := by
      intro e he
      have h22 : W e 2 2 = 1 := by
        rw [W_apply]
        change (-(e : ℂ) * Complex.I) * star (-(e : ℂ) * Complex.I) = 1
        have : ((e : ℂ)) * (e : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← pow_two, he, Complex.ofReal_one]
        have hI := Complex.I_mul_I
        simp only [star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        linear_combination (-Complex.I * Complex.I) * this - hI
      refine ⟨(feas_iff _).2 ⟨W_psd e, by rw [W_apply]; simp, h22⟩, ?_⟩
      rw [tr_re, W_apply, W_apply, W_apply, W_apply]
      simp
      ring
    by_cases hs : 0 ≤ s
    · obtain ⟨h1, h2⟩ := hW 1 (by norm_num)
      exact ⟨W 1, h1, by rw [h2, abs_of_nonneg hs, mul_one]⟩
    · obtain ⟨h1, h2⟩ := hW (-1) (by norm_num)
      exact ⟨W (-1), h1, by rw [h2, abs_of_neg (not_le.1 hs)]; ring⟩
  · rintro r ⟨X, hX, rfl⟩
    rw [feas_iff] at hX
    obtain ⟨hpsd, h1, h2⟩ := hX
    obtain ⟨b1, b2⟩ := w_bounds X hpsd h1 h2
    have h00 : 0 ≤ (X 0 0).re := (Complex.le_def.1 (hpsd.diag_nonneg (i := 0))).1
    have h33 : 0 ≤ (X 3 3).re := (Complex.le_def.1 (hpsd.diag_nonneg (i := 3))).1
    have h33' : 0 ≤ s ^ 2 * (X 3 3).re := mul_nonneg (sq_nonneg s) h33
    rw [tr_re]
    rcases abs_cases s with ⟨h, hs⟩ | ⟨h, hs⟩
    · rw [h]
      nlinarith [mul_nonneg hs (by linarith : (0 : ℝ) ≤ (X 2 1).im - (X 1 2).im + 2)]
    · rw [h]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -s)
        (by linarith : (0 : ℝ) ≤ 2 - ((X 2 1).im - (X 1 2).im))]

end OMA.Aux300154

open OMA.Aux300154 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300154.main) := by
  intro h
  have hc := h 1 4 2 le_rfl (by norm_num) 0 A a herm (fun s => -|s|) least
  have hc2 := hc.2
  have h2 := @hc2 (-1) (Set.mem_univ _) 1 (Set.mem_univ _) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h2

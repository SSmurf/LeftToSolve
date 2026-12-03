import OMAStatements.S_mo_326228
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326228.main := by
  intro h
  obtain ⟨q, hq⟩ := h 2
  let H : Fin 2 → Fin 2 → ℝ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
  let γ : ℝ → Fin 2 → Fin 2 → ℝ := fun t i j => (if i = j then 1 else 0) + t * H i j
  have hcol : ∀ t : ℝ, q (γ t) 1 0 = t / Real.sqrt (1 + t ^ 2) ∧
      (q (γ t) 0 1) ^ 2 + (q (γ t) 1 1) ^ 2 = 1 := by
    intro t
    have hdet : Matrix.det (Matrix.of (γ t)) ≠ 0 := by
      rw [Matrix.det_fin_two]; simp [γ, H]
    obtain ⟨hQ, hR, hpos, -, -⟩ := hq (Matrix.of (γ t)) hdet
    set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (q (γ t)) with hM
    have hQ' : M.transpose * M = 1 := hQ
    have r10 : (M.transpose * Matrix.of (γ t)) 1 0 = 0 := hR 1 0 (by decide)
    have p00 : 0 < (M.transpose * Matrix.of (γ t)) 0 0 := hpos 0
    have e00 := congrFun (congrFun hQ' 0) 0
    have e01 := congrFun (congrFun hQ' 0) 1
    have e11 := congrFun (congrFun hQ' 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
    simp [Matrix.mul_apply, Fin.sum_univ_two, γ, H] at r10 p00
    show M 1 0 = _ ∧ M 0 1 ^ 2 + M 1 1 ^ 2 = 1
    generalize M 0 0 = a at *
    generalize M 0 1 = b at *
    generalize M 1 0 = c at *
    generalize M 1 1 = d at *
    refine ⟨?_, by nlinarith⟩
    have hb : b = -(d * t) := by linarith
    subst hb
    have hd : d ^ 2 * (1 + t ^ 2) = 1 := by nlinarith
    have hd0 : d ≠ 0 := by
      rintro rfl
      norm_num at hd
    have hc : c = a * t := by
      have : d * (c - a * t) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hd0
      · linarith
    subst hc
    have ha2 : a ^ 2 * (1 + t ^ 2) = 1 := by nlinarith
    have ha : 0 < a := by
      have : 0 < a * (1 + t ^ 2) := by nlinarith
      by_contra hn
      rw [not_lt] at hn
      nlinarith [mul_nonneg (neg_nonneg.2 hn) (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
    have hs : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hs0 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h1 : a * Real.sqrt (1 + t ^ 2) = 1 := by
      have h2 : (a * Real.sqrt (1 + t ^ 2)) ^ 2 = 1 ^ 2 := by
        rw [mul_pow, hs, ha2]; norm_num
      exact (sq_eq_sq₀ (by positivity) (by norm_num)).1 h2
    rw [eq_div_iff hs0.ne']
    calc a * t * Real.sqrt (1 + t ^ 2) = (a * Real.sqrt (1 + t ^ 2)) * t := by ring
      _ = t := by rw [h1, one_mul]
  have hdet1 : Matrix.det (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by simp
  obtain ⟨-, -, -, -, L, hL, himg⟩ := hq 1 hdet1
  have h0 : γ 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    funext i j
    simp [γ, Matrix.one_apply]
  have hγ : HasDerivAt γ H 0 := by
    rw [hasDerivAt_pi]; intro i
    rw [hasDerivAt_pi]; intro j
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (H i j)).const_add (if i = j then (1 : ℝ) else 0)
    simpa [γ] using this
  have hL' : HasFDerivAt q L (γ 0) := by rw [h0]; exact hL
  have hcomp := hL'.comp_hasDerivAt (0 : ℝ) hγ
  have hproj : HasDerivAt (fun t => q (γ t) 1 0) (L H 1 0) 0 :=
    (hasDerivAt_pi.1 ((hasDerivAt_pi.1 hcomp) 1)) 0
  have hfun : (fun t => q (γ t) 1 0) = fun t : ℝ => t / Real.sqrt (1 + t ^ 2) := by
    funext t
    exact (hcol t).1
  have hder : HasDerivAt (fun t : ℝ => t / Real.sqrt (1 + t ^ 2)) 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * (0 : ℝ) ^ 1 * 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1
    have h2 := h1.sqrt (by norm_num)
    have h3 := (hasDerivAt_id (0 : ℝ)).div h2 (by norm_num)
    refine HasDerivAt.congr_deriv h3 ?_
    simp
  rw [hfun] at hproj
  have hLH : L H 1 0 = 1 := hproj.unique hder
  have hmem : (fun K : Matrix (Fin 2) (Fin 2) ℝ => L (1 * K : Matrix (Fin 2) (Fin 2) ℝ)) (Matrix.of H) ∈
      (fun K : Matrix (Fin 2) (Fin 2) ℝ => L (1 * K : Matrix (Fin 2) (Fin 2) ℝ)) ''
        {K : Matrix (Fin 2) (Fin 2) ℝ | (∑ i, ∑ j, (K i j) ^ 2) ≤ 1} :=
    Set.mem_image_of_mem _ (by simp [H, Fin.sum_univ_two])
  rw [himg] at hmem
  obtain ⟨K, ⟨hKb, hKs⟩, hK⟩ := hmem
  simp only [Matrix.one_mul] at hK
  have hK10 := congrFun (congrFun hK 1) 0
  change (Matrix.of (q (1 : Matrix (Fin 2) (Fin 2) ℝ)) * K) 1 0 = L H 1 0 at hK10
  have s00 := congrFun (congrFun hKs 0) 0
  have s01 := congrFun (congrFun hKs 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hK10 s00 s01
  simp [Fin.sum_univ_two] at hKb
  have hQ := (hcol 0).2
  rw [h0] at hQ
  rw [hLH] at hK10
  have hK00 : K 0 0 = 0 := by linarith
  rw [hK00, mul_zero, zero_add] at hK10
  generalize q (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d at *
  generalize q (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = b at *
  generalize K 1 0 = k at *
  have hk : 2 * k ^ 2 ≤ 1 := by
    have : K 0 1 = -k := by linarith
    rw [this] at hKb
    nlinarith [sq_nonneg (K 1 1), sq_nonneg (K 0 0)]
  have hd : d ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
  have h1 : (d * k) ^ 2 = 1 := by rw [hK10]; norm_num
  nlinarith [mul_nonneg (sub_nonneg.2 hd) (sq_nonneg k), sq_nonneg k, sq_nonneg d]

import OMAStatements.S_mo_80910
import Mathlib

open Set MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80910.main) := by
  intro h
  have hDopen : IsOpen ({z : ℂ | z.re < 0} ∪ {z : ℂ | z.im < 0}) :=
    (isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt Complex.continuous_im continuous_const)
  have hm : (⟨-1, -1⟩ : ℂ) ∈ {z : ℂ | z.re < 0} ∩ {z : ℂ | z.im < 0} := by
    constructor <;> show (-1 : ℝ) < 0 <;> norm_num
  have hDconn : IsConnected ({z : ℂ | z.re < 0} ∪ {z : ℂ | z.im < 0}) :=
    IsConnected.union ⟨_, hm⟩ ((convex_halfSpace_re_lt 0).isConnected ⟨_, hm.1⟩)
      ((convex_halfSpace_im_lt 0).isConnected ⟨_, hm.2⟩)
  have hDom : OMA.S_mo_80910.Domain ({z : ℂ | z.re < 0} ∪ {z : ℂ | z.im < 0}) :=
    ⟨hDopen, hDconn, ⟨_, Or.inl hm.1⟩⟩
  have hnull : OMA.S_mo_80910.NullProjections (∅ : Set ℂ) := by
    simp [OMA.S_mo_80910.NullProjections]
  have hx : (⟨-1, 10⟩ : ℂ) ∈ ({z : ℂ | z.re < 0} ∪ {z : ℂ | z.im < 0}) \ ∅ := by
    refine ⟨Or.inl ?_, notMem_empty _⟩
    show (-1 : ℝ) < 0
    norm_num
  have hy : (⟨10, -1⟩ : ℂ) ∈ ({z : ℂ | z.re < 0} ∪ {z : ℂ | z.im < 0}) \ ∅ := by
    refine ⟨Or.inr ?_, notMem_empty _⟩
    show (-1 : ℝ) < 0
    norm_num
  obtain ⟨p, hpc, hp0, hp1, hpD, hvar⟩ :=
    h _ ∅ hDom (empty_subset _) hnull _ _ hx hy 1 one_pos
  have hre : ContinuousOn (fun t => (p t).re) (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn hpc
  have hmem : (0 : ℝ) ∈ Icc ((fun t => (p t).re) 0) ((fun t => (p t).re) 1) := by
    simp only [hp0, hp1]
    constructor <;> norm_num
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc zero_le_one hre hmem
  simp only at ht0
  have hpt := (hpD t ht).1
  have him : (p t).im < 0 := by
    rcases hpt with h1 | h1
    · exact absurd (show (p t).re < 0 from h1) (by rw [ht0]; exact lt_irrefl 0)
    · exact h1
  have hsplit := eVariationOn.Icc_add_Icc p (s := univ) ht.1 ht.2 (mem_univ t)
  simp only [univ_inter] at hsplit
  have e1 := eVariationOn.edist_le p (s := Icc (0 : ℝ) t) (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
  have e2 := eVariationOn.edist_le p (s := Icc t (1 : ℝ)) (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2)
  rw [edist_dist] at e1 e2
  have d1 : 10 < dist (p 0) (p t) := by
    rw [hp0, Complex.dist_eq]
    have := Complex.abs_im_le_norm ((⟨-1, 10⟩ : ℂ) - p t)
    rw [Complex.sub_im] at this
    have h10 : ((⟨-1, 10⟩ : ℂ)).im = 10 := rfl
    rw [h10] at this
    have := le_abs_self (10 - (p t).im)
    linarith
  have d2 : 10 ≤ dist (p t) (p 1) := by
    rw [hp1, Complex.dist_eq]
    have := Complex.abs_re_le_norm (p t - (⟨10, -1⟩ : ℂ))
    rw [Complex.sub_re, ht0] at this
    have h10 : ((⟨10, -1⟩ : ℂ)).re = 10 := rfl
    rw [h10] at this
    norm_num at this
    linarith
  have dxy : dist (⟨-1, 10⟩ : ℂ) (⟨10, -1⟩ : ℂ) < 19 := by
    rw [Complex.dist_eq]
    have hsq := Complex.sq_norm ((⟨-1, 10⟩ : ℂ) - ⟨10, -1⟩)
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
    have hr1 : ((⟨-1, 10⟩ : ℂ)).re = -1 := rfl
    have hr2 : ((⟨10, -1⟩ : ℂ)).re = 10 := rfl
    have hi1 : ((⟨-1, 10⟩ : ℂ)).im = 10 := rfl
    have hi2 : ((⟨10, -1⟩ : ℂ)).im = -1 := rfl
    rw [hr1, hr2, hi1, hi2] at hsq
    have hn := norm_nonneg ((⟨-1, 10⟩ : ℂ) - ⟨10, -1⟩)
    nlinarith
  have hsum : ENNReal.ofReal (dist (p 0) (p t) + dist (p t) (p 1)) ≤
      ENNReal.ofReal (dist (⟨-1, 10⟩ : ℂ) (⟨10, -1⟩ : ℂ) + 1) := by
    rw [ENNReal.ofReal_add dist_nonneg dist_nonneg]
    calc ENNReal.ofReal (dist (p 0) (p t)) + ENNReal.ofReal (dist (p t) (p 1))
        ≤ eVariationOn p (Icc 0 t) + eVariationOn p (Icc t 1) := add_le_add e1 e2
      _ = eVariationOn p (Icc 0 1) := hsplit
      _ ≤ _ := hvar
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  linarith

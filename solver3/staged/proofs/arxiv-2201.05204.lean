import OMAStatements.S_arxiv_2201_05204
import Mathlib

namespace OMA.S_arxiv_2201_05204.Proof

open OMA.S_arxiv_2201_05204 MeasureTheory

theorem phi_ge (lam x : ℝ) : max (x - lam) 0 ≤ phi lam x ∧ max (-x - lam) 0 ≤ phi lam x := by
  unfold phi
  have h1 := le_abs_self x
  have h2 := neg_abs_le x
  split_ifs with h
  · exact ⟨max_le (by linarith) (by linarith), max_le (by linarith) (by linarith)⟩
  · rw [not_le] at h
    exact ⟨max_le (by linarith) (le_refl _), max_le (by linarith) (le_refl _)⟩

theorem setEq (a b : ℝ) (hab : a ≤ b) :
    {t : ℝ | sgn (a + t) ≠ sgn (b + t)} = Set.Ico (-b) (-a) := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, sgn]
  by_cases h1 : 0 ≤ a + t
  · have h2 : 0 ≤ b + t := by linarith
    simp only [h1, h2, if_true, ne_eq, not_true_eq_false, false_iff, not_and, not_lt]
    intro _
    linarith
  · by_cases h2 : 0 ≤ b + t
    · simp only [h1, h2, if_true, if_false]
      constructor
      · intro _
        exact ⟨by linarith, by linarith⟩
      · intro _
        norm_num
    · simp only [h1, h2, if_false, ne_eq, not_true_eq_false, false_iff, not_and, not_lt]
      intro h3
      linarith

theorem core (lam a b : ℝ) (hlam : 0 < lam) (hab : a ≤ b) :
    abs (2 * lam * (ProbabilityTheory.cond volume (Set.Icc (-lam) lam)
        {t : ℝ | sgn (a + t) ≠ sgn (b + t)}).toReal - |a - b|) ≤ phi lam a + phi lam b := by
  rw [setEq a b hab, ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]
  have h2l : lam - -lam = 2 * lam := by ring
  rw [h2l, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
  set S := Set.Icc (-lam) lam ∩ Set.Ico (-b) (-a) with hS
  have hfin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (Set.inter_subset_left : S ⊆ Set.Icc (-lam) lam))
  have h1 : (volume S).toReal ≤ b - a := by
    have := ENNReal.toReal_mono (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono (Set.inter_subset_right : S ⊆ Set.Ico (-b) (-a)))
    rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)] at this
    linarith
  have h2 : b - a ≤ (volume S).toReal + max (b - lam) 0 + max (-a - lam) 0 := by
    have hsub : Set.Ico (-b) (-a) ⊆ S ∪ (Set.Ico (-b) (-lam) ∪ Set.Ioc lam (-a)) := by
      intro t ht
      by_cases h : t ∈ Set.Icc (-lam) lam
      · exact Or.inl ⟨h, ht⟩
      · right
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h
        · exact Or.inl ⟨ht.1, h⟩
        · exact Or.inr ⟨h, ht.2.le⟩
    have hle : volume (Set.Ico (-b) (-a)) ≤
        volume S + (ENNReal.ofReal (b - lam) + ENNReal.ofReal (-a - lam)) := by
      refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)
      refine add_le_add le_rfl (le_trans (measure_union_le _ _) ?_)
      rw [Real.volume_Ico, Real.volume_Ioc]
      refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
      · congr 1; ring
      · congr 1
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.add_ne_top.2
      ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩⟩) hle
    rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_add hfin
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩),
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at this
    linarith
  have h3 := (phi_ge lam b).1
  have h4 := (phi_ge lam a).2
  rw [abs_of_nonpos (by linarith : a - b ≤ 0), abs_le]
  constructor <;> linarith

end OMA.S_arxiv_2201_05204.Proof

open OMA.S_arxiv_2201_05204 OMA.S_arxiv_2201_05204.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05204.main := by
  intro lam hlam a b
  rcases le_total a b with hab | hab
  · exact core lam a b hlam hab
  · have hset : {t : ℝ | sgn (a + t) ≠ sgn (b + t)} = {t : ℝ | sgn (b + t) ≠ sgn (a + t)} := by
      ext t
      exact ne_comm
    rw [hset, abs_sub_comm a b, add_comm (phi lam a)]
    exact core lam b a hlam hab

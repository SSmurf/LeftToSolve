import OMAStatements.S_mo_427684
import Mathlib

namespace OMA.Aux427684

variable {n : ℕ} (S : Finset (Fin n)) (p b : Fin n → ℝ)

theorem tangent (hp : ∀ i ∈ S, 0 < p i) (f g : ℝ)
    (hf : ∀ i ∈ S, 0 < 1 + b i * f) (hg : ∀ i ∈ S, 0 < 1 + b i * g) :
    ∑ i ∈ S, p i * Real.log (1 + b i * g)
      ≤ ∑ i ∈ S, p i * Real.log (1 + b i * f)
        + (g - f) * ∑ i ∈ S, p i * b i / (1 + b i * f) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hx := hf i hi
  have hy := hg i hi
  have h1 : Real.log (1 + b i * g) - Real.log (1 + b i * f)
      ≤ (g - f) * b i / (1 + b i * f) := by
    rw [← Real.log_div hy.ne' hx.ne']
    have h2 := Real.log_le_sub_one_of_pos (div_pos hy hx)
    have e : (1 + b i * g) / (1 + b i * f) - 1 = (g - f) * b i / (1 + b i * f) := by
      field_simp
      ring
    linarith
  have hp' := (hp i hi).le
  have h3 := mul_le_mul_of_nonneg_left h1 hp'
  have e2 : p i * ((g - f) * b i / (1 + b i * f)) = (g - f) * (p i * b i / (1 + b i * f)) := by
    ring
  linarith

theorem numid (f : ℝ) (hf : ∀ i ∈ S, 0 < 1 + b i * f) :
    ∑ i ∈ S, p i * b i * ∏ j ∈ S.erase i, (1 + b j * f)
      = (∑ i ∈ S, p i * b i / (1 + b i * f)) * ∏ j ∈ S, (1 + b j * f) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase S _ hi]
  have := (hf i hi).ne'
  generalize (∏ j ∈ S.erase i, (1 + b j * f)) = Q
  field_simp

theorem exists_max (hS : S.Nonempty) (hp : ∀ i ∈ S, 0 < p i) :
    ∃ f ∈ Set.Icc (0 : ℝ) 1, (∀ i ∈ S, 0 < 1 + b i * f) ∧
      ∀ g ∈ Set.Icc (0 : ℝ) 1, (∀ i ∈ S, 0 < 1 + b i * g) →
        ∑ i ∈ S, p i * Real.log (1 + b i * g) ≤ ∑ i ∈ S, p i * Real.log (1 + b i * f) := by
  obtain ⟨i0, hi0, hmin⟩ := S.exists_min_image p hS
  have hpm : 0 < p i0 := hp i0 hi0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ i ∈ S, p i * Real.log (1 + |b i|) := ⟨_, rfl⟩
  have hT : ∀ i ∈ S, 0 ≤ p i * Real.log (1 + |b i|) := fun i hi =>
    mul_nonneg (hp i hi).le (Real.log_nonneg (by linarith [abs_nonneg (b i)]))
  have hK0 : 0 ≤ K := hK ▸ Finset.sum_nonneg hT
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.exp (-(K + 1) / p i0) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ Real.exp_pos _
  have hε1 : ε ≤ 1 := by
    rw [hε]
    apply Real.exp_le_one_iff.2
    apply div_nonpos_of_nonpos_of_nonneg <;> linarith
  have hCc : IsCompact (Set.Icc (0 : ℝ) 1 ∩ {f | ∀ i ∈ S, ε ≤ 1 + b i * f}) := by
    apply isCompact_Icc.inter_right
    have : {f : ℝ | ∀ i ∈ S, ε ≤ 1 + b i * f} = ⋂ i ∈ S, {f : ℝ | ε ≤ 1 + b i * f} := by
      ext f
      simp
    rw [this]
    exact isClosed_biInter fun i _ => isClosed_le continuous_const (by fun_prop)
  have h0C : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ {f | ∀ i ∈ S, ε ≤ 1 + b i * f} :=
    ⟨⟨le_rfl, zero_le_one⟩, fun i _ => by simpa using hε1⟩
  have hcont : ContinuousOn (fun f => ∑ i ∈ S, p i * Real.log (1 + b i * f))
      (Set.Icc (0 : ℝ) 1 ∩ {f | ∀ i ∈ S, ε ≤ 1 + b i * f}) := by
    apply continuousOn_finsetSum
    intro i hi
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.log (by fun_prop)
    intro f hf
    have := hf.2 i hi
    linarith
  obtain ⟨f0, hf0C, hf0max⟩ := hCc.exists_isMaxOn ⟨0, h0C⟩ hcont
  refine ⟨f0, hf0C.1, fun i hi => lt_of_lt_of_le hε0 (hf0C.2 i hi), ?_⟩
  intro g hg hgs
  by_cases hgC : g ∈ Set.Icc (0 : ℝ) 1 ∩ {f | ∀ i ∈ S, ε ≤ 1 + b i * f}
  · exact hf0max hgC
  · have hex : ∃ i ∈ S, 1 + b i * g < ε := by
      by_contra hc
      apply hgC
      refine ⟨hg, fun i hi => ?_⟩
      by_contra hlt
      exact hc ⟨i, hi, not_le.1 hlt⟩
    obtain ⟨i, hi, hlt⟩ := hex
    have hG0 : (∑ j ∈ S, p j * Real.log (1 + b j * 0)) = 0 := by simp
    have h0le : (∑ j ∈ S, p j * Real.log (1 + b j * 0))
        ≤ ∑ j ∈ S, p j * Real.log (1 + b j * f0) := hf0max h0C
    have hbound : ∑ j ∈ S, p j * Real.log (1 + b j * g)
        ≤ ∑ j ∈ S, (p j * Real.log (1 + |b j|) + if j = i then -(K + 1) else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      have hpj := hp j hj
      have hy := hgs j hj
      have hle : 1 + b j * g ≤ 1 + |b j| := by
        have hg' : |g| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [hg.1, hg.2]
        have : b j * g ≤ |b j| := by
          calc b j * g ≤ |b j * g| := le_abs_self _
            _ = |b j| * |g| := abs_mul _ _
            _ ≤ |b j| * 1 := mul_le_mul_of_nonneg_left hg' (abs_nonneg _)
            _ = |b j| := mul_one _
        linarith
      have hlog : Real.log (1 + b j * g) ≤ Real.log (1 + |b j|) := Real.log_le_log hy hle
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl]
        have h1 : Real.log (1 + b j * g) ≤ Real.log ε := Real.log_le_log hy hlt.le
        have h2 : Real.log ε = -(K + 1) / p i0 := by rw [hε, Real.log_exp]
        have h3 : p j * Real.log (1 + b j * g) ≤ p j * (-(K + 1) / p i0) := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left h1 hpj.le
        have h5 : 1 ≤ p j / p i0 := (one_le_div hpm).2 (hmin j hj)
        have e : p j * (-(K + 1) / p i0) = -(K + 1) * (p j / p i0) := by ring
        have h4 : p j * (-(K + 1) / p i0) ≤ -(K + 1) := by
          rw [e]
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K + 1) (sub_nonneg.2 h5)]
        linarith [hT j hj]
      · rw [if_neg hji, add_zero]
        exact mul_le_mul_of_nonneg_left hlog hpj.le
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hi, ← hK] at hbound
    linarith

theorem sign_right (hp : ∀ i ∈ S, 0 < p i) (f : ℝ) (hf : ∀ i ∈ S, 0 < 1 + b i * f)
    (hf0 : 0 ≤ f) (hf1 : f < 1)
    (hmax : ∀ g ∈ Set.Icc (0 : ℝ) 1, (∀ i ∈ S, 0 < 1 + b i * g) →
      ∑ i ∈ S, p i * Real.log (1 + b i * g) ≤ ∑ i ∈ S, p i * Real.log (1 + b i * f)) :
    ∑ i ∈ S, p i * b i / (1 + b i * f) ≤ 0 := by
  by_contra hD
  have hD' := not_le.1 hD
  have hU : IsOpen {g : ℝ | ∀ i ∈ S, 0 < 1 + b i * g} := by
    have : {g : ℝ | ∀ i ∈ S, 0 < 1 + b i * g} = ⋂ i ∈ S, {g : ℝ | 0 < 1 + b i * g} := by
      ext g
      simp
    rw [this]
    exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (by fun_prop)
  have hDc : ContinuousOn (fun g => ∑ i ∈ S, p i * b i / (1 + b i * g))
      {g : ℝ | ∀ i ∈ S, 0 < 1 + b i * g} := by
    apply continuousOn_finsetSum
    intro i hi
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro g hg
    exact (hg i hi).ne'
  have hV := hDc.isOpen_inter_preimage hU (isOpen_Ioi (a := (0 : ℝ)))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV f ⟨hf, hD'⟩
  have hmin0 : 0 < min (δ / 2) (1 - f) := lt_min (by linarith) (by linarith)
  have hminl := min_le_left (δ / 2) (1 - f)
  have hminr := min_le_right (δ / 2) (1 - f)
  have hgb : f + min (δ / 2) (1 - f) ∈ Metric.ball f δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨hgU, hgD⟩ := hball hgb
  have ht := tangent S p b hp (f + min (δ / 2) (1 - f)) f hgU hf
  have hm := hmax (f + min (δ / 2) (1 - f)) ⟨by linarith, by linarith⟩ hgU
  have hgD' : 0 < ∑ i ∈ S, p i * b i / (1 + b i * (f + min (δ / 2) (1 - f))) := hgD
  have : (f - (f + min (δ / 2) (1 - f)))
      * ∑ i ∈ S, p i * b i / (1 + b i * (f + min (δ / 2) (1 - f))) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hgD'
  linarith

theorem sign_left (hp : ∀ i ∈ S, 0 < p i) (f : ℝ) (hf : ∀ i ∈ S, 0 < 1 + b i * f)
    (hf0 : 0 < f) (hf1 : f ≤ 1)
    (hmax : ∀ g ∈ Set.Icc (0 : ℝ) 1, (∀ i ∈ S, 0 < 1 + b i * g) →
      ∑ i ∈ S, p i * Real.log (1 + b i * g) ≤ ∑ i ∈ S, p i * Real.log (1 + b i * f)) :
    0 ≤ ∑ i ∈ S, p i * b i / (1 + b i * f) := by
  by_contra hD
  have hD' := not_le.1 hD
  have hU : IsOpen {g : ℝ | ∀ i ∈ S, 0 < 1 + b i * g} := by
    have : {g : ℝ | ∀ i ∈ S, 0 < 1 + b i * g} = ⋂ i ∈ S, {g : ℝ | 0 < 1 + b i * g} := by
      ext g
      simp
    rw [this]
    exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (by fun_prop)
  have hDc : ContinuousOn (fun g => ∑ i ∈ S, p i * b i / (1 + b i * g))
      {g : ℝ | ∀ i ∈ S, 0 < 1 + b i * g} := by
    apply continuousOn_finsetSum
    intro i hi
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro g hg
    exact (hg i hi).ne'
  have hV := hDc.isOpen_inter_preimage hU (isOpen_Iio (a := (0 : ℝ)))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV f ⟨hf, hD'⟩
  have hmin0 : 0 < min (δ / 2) f := lt_min (by linarith) hf0
  have hminl := min_le_left (δ / 2) f
  have hminr := min_le_right (δ / 2) f
  have hgb : f - min (δ / 2) f ∈ Metric.ball f δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨hgU, hgD⟩ := hball hgb
  have ht := tangent S p b hp (f - min (δ / 2) f) f hgU hf
  have hm := hmax (f - min (δ / 2) f) ⟨by linarith, by linarith⟩ hgU
  have hgD' : ∑ i ∈ S, p i * b i / (1 + b i * (f - min (δ / 2) f)) < 0 := hgD
  have : (f - (f - min (δ / 2) f))
      * ∑ i ∈ S, p i * b i / (1 + b i * (f - min (δ / 2) f)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hgD'
  linarith

end OMA.Aux427684

open OMA.S_mo_427684 OMA.Aux427684 in
theorem OMA.solution : type_of% @OMA.S_mo_427684.main := by
  intro n p b hp0 hsum
  have hmem : ∀ i, i ∈ OMA.S_mo_427684.support p ↔ 0 < p i := by
    intro i
    unfold OMA.S_mo_427684.support
    simp
  have hp : ∀ i ∈ OMA.S_mo_427684.support p, 0 < p i := fun i hi => (hmem i).1 hi
  have hS : (OMA.S_mo_427684.support p).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hz : ∀ i, p i = 0 := by
      intro i
      have h1 : ¬ 0 < p i := by
        rw [← hmem i, hne]
        simp
      exact le_antisymm (not_lt.1 h1) (hp0 i)
    have : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ => hz i
    linarith
  refine ⟨?_, ?_⟩
  · exact exists_max (OMA.S_mo_427684.support p) p b hS hp
  · intro f hf hsolv
    have hnum : numerator p b f = (∑ i ∈ OMA.S_mo_427684.support p, p i * b i / (1 + b i * f))
        * ∏ j ∈ OMA.S_mo_427684.support p, (1 + b j * f) :=
      numid (OMA.S_mo_427684.support p) p b f hsolv
    have hP : 0 < ∏ j ∈ OMA.S_mo_427684.support p, (1 + b j * f) :=
      Finset.prod_pos hsolv
    constructor
    · intro hmax
      have c1 : f < 1 → ∑ i ∈ OMA.S_mo_427684.support p, p i * b i / (1 + b i * f) ≤ 0 :=
        fun h => sign_right (OMA.S_mo_427684.support p) p b hp f hsolv hf.1 h hmax
      have c2 : 0 < f → 0 ≤ ∑ i ∈ OMA.S_mo_427684.support p, p i * b i / (1 + b i * f) :=
        fun h => sign_left (OMA.S_mo_427684.support p) p b hp f hsolv h hf.2 hmax
      rcases eq_or_lt_of_le hf.1 with h0 | h0
      · left
        refine ⟨h0.symm, ?_⟩
        rw [hnum]
        exact mul_nonpos_of_nonpos_of_nonneg (c1 (by linarith)) hP.le
      · rcases eq_or_lt_of_le hf.2 with h1 | h1
        · right; right
          refine ⟨h1, ?_⟩
          rw [hnum]
          exact mul_nonneg (c2 h0) hP.le
        · right; left
          refine ⟨h0, h1, ?_⟩
          rw [hnum, le_antisymm (c1 h1) (c2 h0), zero_mul]
    · intro hcase g hg hgs
      have ht := tangent (OMA.S_mo_427684.support p) p b hp f g hsolv hgs
      have hgoal : (g - f) * ∑ i ∈ OMA.S_mo_427684.support p, p i * b i / (1 + b i * f) ≤ 0 := by
        rcases hcase with ⟨h0, hn⟩ | ⟨h0, h1, hn⟩ | ⟨h1, hn⟩
        · rw [hnum] at hn
          have hD := nonpos_of_mul_nonpos_left hn hP
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hg.1]) hD
        · rw [hnum] at hn
          rcases mul_eq_zero.1 hn with hD | hD
          · rw [hD, mul_zero]
          · exact absurd hD hP.ne'
        · rw [hnum] at hn
          have hD := nonneg_of_mul_nonneg_left hn hP
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hg.2]) hD
      show ∑ i ∈ OMA.S_mo_427684.support p, p i * Real.log (1 + b i * g)
        ≤ ∑ i ∈ OMA.S_mo_427684.support p, p i * Real.log (1 + b i * f)
      linarith

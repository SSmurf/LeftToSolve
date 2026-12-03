import OMAStatements.S_arxiv_2502_07134

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_07134.main := by
  intro k S
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨0, by simp [hS]⟩
    · obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup' hS (fun v : ℤ × ℤ => v.1 + v.2)
      obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_inf' hS (fun v : ℤ × ℤ => v.1 + v.2)
      obtain ⟨p', hp', hpe'⟩ := Finset.exists_mem_eq_sup' hS (fun v : ℤ × ℤ => v.1 - v.2)
      obtain ⟨q', hq', hqe'⟩ := Finset.exists_mem_eq_inf' hS (fun v : ℤ × ℤ => v.1 - v.2)
      have bu1 : ∀ v ∈ S, q.1 + q.2 ≤ v.1 + v.2 := fun v hv =>
        le_trans (le_of_eq hqe.symm) (Finset.inf'_le (fun v : ℤ × ℤ => v.1 + v.2) hv)
      have bu2 : ∀ v ∈ S, v.1 + v.2 ≤ p.1 + p.2 := fun v hv =>
        le_trans (Finset.le_sup' (fun v : ℤ × ℤ => v.1 + v.2) hv) (le_of_eq hpe)
      have bw1 : ∀ v ∈ S, q'.1 - q'.2 ≤ v.1 - v.2 := fun v hv =>
        le_trans (le_of_eq hqe'.symm) (Finset.inf'_le (fun v : ℤ × ℤ => v.1 - v.2) hv)
      have bw2 : ∀ v ∈ S, v.1 - v.2 ≤ p'.1 - p'.2 := fun v hv =>
        le_trans (Finset.le_sup' (fun v : ℤ × ℤ => v.1 - v.2) hv) (le_of_eq hpe')
      have hU : (p.1 + p.2) - (q.1 + q.2) ≤ (k : ℤ) := by
        have := h p hp q hq
        have h1 := le_abs_self (p.1 - q.1)
        have h2 := le_abs_self (p.2 - q.2)
        linarith
      have hW : (p'.1 - p'.2) - (q'.1 - q'.2) ≤ (k : ℤ) := by
        have := h p' hp' q' hq'
        have h1 := le_abs_self (p'.1 - q'.1)
        have h2 := neg_abs_le (p'.2 - q'.2)
        linarith
      have a5 : ((p.1 : ℝ) + p.2) - (q.1 + q.2) ≤ k := by exact_mod_cast hU
      have a6 : ((p'.1 : ℝ) - p'.2) - (q'.1 - q'.2) ≤ k := by exact_mod_cast hW
      obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = (((q.1 : ℝ) + q.2 + p.1 + p.2) / 2
          + ((q'.1 : ℝ) - q'.2 + p'.1 - p'.2) / 2) / 2 := ⟨_, rfl⟩
      obtain ⟨c2, hc2⟩ : ∃ c2 : ℝ, c2 = (((q.1 : ℝ) + q.2 + p.1 + p.2) / 2
          - ((q'.1 : ℝ) - q'.2 + p'.1 - p'.2) / 2) / 2 := ⟨_, rfl⟩
      refine ⟨(c1, c2), fun v hv => ?_⟩
      dsimp only
      have a1 : (q.1 : ℝ) + q.2 ≤ v.1 + v.2 := by exact_mod_cast bu1 v hv
      have a2 : (v.1 : ℝ) + v.2 ≤ p.1 + p.2 := by exact_mod_cast bu2 v hv
      have a3 : (q'.1 : ℝ) - q'.2 ≤ v.1 - v.2 := by exact_mod_cast bw1 v hv
      have a4 : (v.1 : ℝ) - v.2 ≤ p'.1 - p'.2 := by exact_mod_cast bw2 v hv
      rcases abs_cases ((v.1 : ℝ) - c1) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases ((v.2 : ℝ) - c2) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> linarith
  · rintro ⟨c, hc⟩ v hv w hw
    have h1 := hc v hv
    have h2 := hc w hw
    have t1 := abs_sub_le (v.1 : ℝ) c.1 w.1
    have t2 := abs_sub_le (v.2 : ℝ) c.2 w.2
    rw [abs_sub_comm c.1 (w.1 : ℝ)] at t1
    rw [abs_sub_comm c.2 (w.2 : ℝ)] at t2
    have key : ((|v.1 - w.1| + |v.2 - w.2| : ℤ) : ℝ) < (k : ℝ) + 1 := by
      push_cast
      linarith
    have : |v.1 - w.1| + |v.2 - w.2| < (k : ℤ) + 1 := by exact_mod_cast key
    exact Int.lt_add_one_iff.1 this

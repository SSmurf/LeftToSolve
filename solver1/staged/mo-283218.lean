import OMAStatements.S_mo_283218

open OMA.S_mo_283218

theorem OMA.solution : type_of% @OMA.S_mo_283218.main := by
  intro r p hp0 hp1 n hn ε hε
  obtain ⟨X, hX⟩ : ∃ X : Fin r → ℝ, ∀ a, X a = information (p a) - entropy p := ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : (Fin n → Fin r) → ℝ, ∀ w, S w = ∑ i, X (w i) := ⟨_, fun _ => rfl⟩
  have hent : ∑ a, p a * information (p a) = entropy p := rfl
  have hm : ∑ a, p a * X a = 0 := by
    simp only [hX, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, hent, sub_self]
  have hpair : ∀ i j : Fin n, ∑ w : Fin n → Fin r, mass p w * (X (w i) * X (w j)) =
      if i = j then ∑ a, p a * X a ^ 2 else 0 := by
    intro i j
    have e1 : ∀ w : Fin n → Fin r, mass p w * (X (w i) * X (w j)) =
        ∏ k, (p (w k) * (if k = i then X (w k) else 1) * (if k = j then X (w k) else 1)) := by
      intro w
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp only [Finset.mem_univ, if_true, mass]
      ring
    have e2 := (Fintype.prod_sum (fun (k : Fin n) (a : Fin r) =>
      p a * (if k = i then X a else 1) * (if k = j then X a else 1))).symm
    simp_rw [e1]
    rw [e2]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.prod_eq_single i]
      · simp only [if_true]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      · intro k _ hk
        simp only [hk, if_false, mul_one, hp1]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · rw [if_neg hij]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [if_true, hij, if_false, mul_one, hm]
  have hsq : ∑ w : Fin n → Fin r, mass p w * S w ^ 2 = n * ∑ a, p a * X a ^ 2 := by
    calc ∑ w : Fin n → Fin r, mass p w * S w ^ 2
        = ∑ w : Fin n → Fin r, ∑ i, ∑ j, mass p w * (X (w i) * X (w j)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hS, sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ i, ∑ j, ∑ w : Fin n → Fin r, mass p w * (X (w i) * X (w j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ j : Fin n, (if i = j then ∑ a, p a * X a ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpair i j
      _ = n * ∑ a, p a * X a ^ 2 := by
          simp [Finset.sum_ite_eq]
  have hnε : 0 < (n : ℝ) * ε := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hpt : ∀ w : Fin n → Fin r,
      (if mass p w < (2 : ℝ) ^ (-(n : ℝ) * (entropy p + ε)) ∨
          (2 : ℝ) ^ (-(n : ℝ) * (entropy p - ε)) < mass p w then mass p w else 0) ≤
        mass p w * S w ^ 2 / ((n : ℝ) * ε) ^ 2 := by
    intro w
    have hmass0 : 0 ≤ mass p w := Finset.prod_nonneg fun i _ => hp0 _
    split_ifs with hat
    · rcases eq_or_lt_of_le hmass0 with h0 | hpos
      · rw [← h0]
        simp
      · have hall : ∀ i, 0 < p (w i) := by
          intro i
          rcases eq_or_lt_of_le (hp0 (w i)) with h | h
          · exfalso
            have : mass p w = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h.symm
            linarith
          · exact h
        have hlog : Real.logb 2 (mass p w) = -(S w + n * entropy p) := by
          unfold mass
          rw [Real.logb, Real.log_prod (fun i _ => (hall i).ne'), Finset.sum_div, hS]
          simp only [hX, information, Real.logb, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib]
          ring
        have key : ((n : ℝ) * ε) ^ 2 < S w ^ 2 := by
          rcases hat with h | h
          · have h' := (Real.logb_lt_iff_lt_rpow (by norm_num) hpos).2 h
            rw [hlog] at h'
            nlinarith
          · have h' := (Real.lt_logb_iff_rpow_lt (by norm_num) hpos).2 h
            rw [hlog] at h'
            nlinarith
        rw [le_div_iff₀ (by positivity)]
        nlinarith
    · positivity
  calc (∑ w : Fin n → Fin r, if mass p w < (2 : ℝ) ^ (-(n : ℝ) * (entropy p + ε)) ∨
          (2 : ℝ) ^ (-(n : ℝ) * (entropy p - ε)) < mass p w then mass p w else 0)
      ≤ ∑ w : Fin n → Fin r, mass p w * S w ^ 2 / ((n : ℝ) * ε) ^ 2 :=
        Finset.sum_le_sum fun w _ => hpt w
    _ = (∑ w : Fin n → Fin r, mass p w * S w ^ 2) / ((n : ℝ) * ε) ^ 2 := by
        rw [Finset.sum_div]
    _ = (n * ∑ a, p a * X a ^ 2) / ((n : ℝ) * ε) ^ 2 := by rw [hsq]
    _ = (∑ a, p a * (information (p a) - entropy p) ^ 2) / ((n : ℝ) * ε ^ 2) := by
        simp only [hX]
        have : (n : ℝ) ≠ 0 := by positivity
        field_simp

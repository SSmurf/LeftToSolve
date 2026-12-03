  classical
  obtain ⟨TriOK, hTri⟩ : ∃ T : Fin 14 → Fin 14 → Fin 14 → Prop, T = fun u v w =>
      ∀ c : Fin 7, avoids3 (row u c) (row v c) (row w c) := ⟨_, rfl⟩
  obtain ⟨Good, hGood⟩ : ∃ G : ∀ L : ℕ, (Fin L → Fin 14) → Prop, G = fun L x =>
      ∀ i j l : Fin L, (j : ℕ) = i + 1 → (l : ℕ) = j + 1 → TriOK (x i) (x j) (x l) := ⟨_, rfl⟩
  have hR : ∀ d0 d1 d2 : Fin 14, TriOK d0 d1 d2 ↔ ARITH := by
    intro d0 d1 d2
    rw [hTri]
    exact hTR d0 d1 d2
  have hcard : ∀ n : ℕ, a (n + 1) =
      (Finset.univ.filter (fun y : Fin (n + 1 + 2) → Fin 14 => Good (n + 1 + 2) y)).card := by
    intro n
    unfold a
    rw [if_neg (by omega : ¬ (n + 1 = 0)), Fintype.card_subtype]
    symm
    refine Finset.card_bij (fun y _ => fun i => row (y i)) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hGood, hTri] at hy ⊢
      unfold isValid
      exact ⟨fun r c => hrow (y r) c, fun c r =>
        hy ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ ⟨r.1 + 2, by omega⟩ rfl rfl c⟩
    · intro y1 _ y2 _ h
      funext i
      exact hinj _ _ (congrFun h i)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      unfold isValid at hA
      obtain ⟨hA1, hA2⟩ := hA
      choose y hy using fun i => hsurj (A i) (hA1 i)
      refine ⟨y, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hGood, hTri]
        intro i j l h1 h2 c
        have e1 : (⟨i.1 + 1, by omega⟩ : Fin (n + 1 + 2)) = j := Fin.ext h1.symm
        have e2 : (⟨i.1 + 2, by omega⟩ : Fin (n + 1 + 2)) = l := Fin.ext (by rw [h2, h1])
        have := hA2 c ⟨i.1, by omega⟩
        rw [e1, e2] at this
        rw [← hy i, ← hy j, ← hy l]
        exact this
      · funext i
        exact (hy i).symm
  have Lcons : ∀ (n : ℕ) (u : Fin 14) (y : Fin (n + 2) → Fin 14),
      Good (n + 1 + 2) (Fin.cons u y : Fin (n + 1 + 2) → Fin 14) ↔
        TriOK u (y 0) (y (Fin.succ 0)) ∧ Good (n + 2) y := by
    intro n u y
    simp only [hGood]
    constructor
    · intro h
      refine ⟨?_, fun i j l h1 h2 => ?_⟩
      · exact h 0 (Fin.succ 0) (Fin.succ (Fin.succ 0)) (by simp) (by simp)
      · exact h i.succ j.succ l.succ (by simp [h1]) (by simp [h2])
    · rintro ⟨h0, hy⟩ i j l h1 h2
      induction j using Fin.cases with
      | zero => simp at h1
      | succ j' =>
        induction l using Fin.cases with
        | zero => simp at h2
        | succ l' =>
          induction i using Fin.cases with
          | zero =>
            have hj : j' = 0 := Fin.ext (by simpa using h1)
            subst hj
            have hl : l' = Fin.succ 0 := Fin.ext (by simpa using h2)
            subst hl
            exact h0
          | succ i' =>
            exact hy i' j' l' (by simpa using h1) (by simpa using h2)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Fin 14 → Fin 14 → ℤ, c = fun n u v =>
      ((Finset.univ.filter (fun x : Fin (n + 2) → Fin 14 =>
        Good (n + 2) x ∧ x 0 = u ∧ x (Fin.succ 0) = v)).card : ℤ) := ⟨_, rfl⟩
  have L1 : ∀ n : ℕ, (a (n + 1) : ℤ) = ∑ p : Fin 14 × Fin 14, c (n + 1) p.1 p.2 := by
    intro n
    rw [hcard, Finset.card_eq_sum_card_fiberwise (f := fun x => (x 0, x (Fin.succ 0))) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)), hc]
    push_cast
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.filter_filter]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
  have L2 : ∀ u v : Fin 14, c 0 u v = 1 := by
    intro u v
    rw [hc]
    beta_reduce
    have : (Finset.univ.filter (fun x : Fin (0 + 2) → Fin 14 =>
        Good (0 + 2) x ∧ x 0 = u ∧ x (Fin.succ 0) = v)) =
        {(Fin.cons u (fun _ => v) : Fin (0 + 2) → Fin 14)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hx0, hx1⟩
        funext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simpa using hx0
        · have hi : i' = 0 := Fin.ext (by omega)
          rw [hi]
          simpa using hx1
      · rintro rfl
        refine ⟨?_, by simp, by simp⟩
        simp only [hGood]
        intro i j l h1 h2
        omega
    rw [this]
    simp
  have L3 : ∀ (n : ℕ) (u v : Fin 14), c (n + 1) u v =
      ∑ w : Fin 14, (if TriOK u v w then 1 else 0) * c n v w := by
    intro n u v
    rw [hc]
    simp only
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x (Fin.succ (Fin.succ 0))) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    push_cast
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.filter_filter]
    split_ifs with h
    · rw [one_mul]
      congr 1
      refine Finset.card_nbij' (fun x => Fin.tail x) (fun y => Fin.cons u y) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
        obtain ⟨⟨hg, h0, h1⟩, h2⟩ := hx
        rw [← Fin.cons_self_tail x, h0] at hg
        exact ⟨((Lcons n u _).mp hg).2, h1, h2⟩
      · intro y hy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
        obtain ⟨hg, h0, h1⟩ := hy
        refine ⟨⟨(Lcons n u y).mpr ⟨by rw [h0, h1]; exact h, hg⟩, rfl, h0⟩, h1⟩
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
        obtain ⟨⟨hg, h0, h1⟩, h2⟩ := hx
        show Fin.cons u (Fin.tail x) = x
        rw [← h0]
        exact Fin.cons_self_tail x
      · intro y hy
        simp
    · rw [zero_mul]
      have : (Finset.univ.filter (fun x : Fin (n + 1 + 2) → Fin 14 =>
          (Good (n + 1 + 2) x ∧ x 0 = u ∧ x (Fin.succ 0) = v) ∧ x (Fin.succ (Fin.succ 0)) = w)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hg, h0, h1⟩, h2⟩
        rw [← Fin.cons_self_tail x, h0] at hg
        have := ((Lcons n u _).mp hg).1
        exact h (by rw [← h1, ← h2]; exact this)
      rw [this]
      simp

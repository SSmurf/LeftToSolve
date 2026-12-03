  classical
  have Lcons : ∀ (n : ℕ) (u : Fin 4 → Fin 2) (y : Fin (n + 2) → Fin 4 → Fin 2),
      Good (Fin.cons u y : Fin (n + 3) → Fin 4 → Fin 2) ↔
        TriOK u (y 0) (y (Fin.succ 0)) ∧ Good y := by
    intro n u y
    unfold Good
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
  obtain ⟨c, hc⟩ : ∃ c : ℕ → (Fin 4 → Fin 2) → (Fin 4 → Fin 2) → ℤ, c = fun n u v =>
      ((Finset.univ.filter (fun x : Fin (n + 2) → Fin 4 → Fin 2 =>
        Good x ∧ x 0 = u ∧ x (Fin.succ 0) = v)).card : ℤ) := ⟨_, rfl⟩
  have L1 : ∀ n : ℕ, (a n : ℤ) = ∑ p : (Fin 4 → Fin 2) × (Fin 4 → Fin 2), c n p.1 p.2 := by
    intro n
    have h0 : a n = (Finset.univ.filter (fun x : Fin (n + 2) → Fin 4 → Fin 2 => Good x)).card := by
      unfold a
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h0, Finset.card_eq_sum_card_fiberwise (f := fun x => (x 0, x (Fin.succ 0))) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)), hc]
    push_cast
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.filter_filter]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
  have L2 : ∀ u v : Fin 4 → Fin 2, c 0 u v = 1 := by
    intro u v
    rw [hc]
    beta_reduce
    have : (Finset.univ.filter (fun x : Fin (0 + 2) → Fin 4 → Fin 2 =>
        Good x ∧ x 0 = u ∧ x (Fin.succ 0) = v)) =
        {(Fin.cons u (fun _ => v) : Fin (0 + 2) → Fin 4 → Fin 2)} := by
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
        intro i j l h1 h2
        omega
    rw [this]
    simp
  have L3 : ∀ (n : ℕ) (u v : Fin 4 → Fin 2), c (n + 1) u v =
      ∑ w : Fin 4 → Fin 2, (if TriOK u v w then 1 else 0) * c n v w := by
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
      have : (Finset.univ.filter (fun x : Fin (n + 1 + 2) → Fin 4 → Fin 2 =>
          (Good x ∧ x 0 = u ∧ x (Fin.succ 0) = v) ∧ x (Fin.succ (Fin.succ 0)) = w)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hg, h0, h1⟩, h2⟩
        rw [← Fin.cons_self_tail x, h0] at hg
        have := ((Lcons n u _).mp hg).1
        exact h (by rw [← h1, ← h2]; exact this)
      rw [this]
      simp

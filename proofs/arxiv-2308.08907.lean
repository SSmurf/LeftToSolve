import OMAStatements.S_arxiv_2308_08907

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_08907.main := by
  intro K _ f hf
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  set S := {p : Polynomial K | p.Monic ∧ Irreducible p ∧ ∃ a : Polynomial K, p ∣ f.eval a}
    with hS
  set P : Polynomial K := ∏ p ∈ hfin.toFinset, p with hP
  have hPdvd : ∀ p ∈ S, p ∣ P := fun p hp =>
    Finset.dvd_prod_of_mem (fun q => q) (hfin.mem_toFinset.mpr hp)
  have hPmonic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun p hp => (hfin.mem_toFinset.mp hp).1)
  have hP0 : P ≠ 0 := hPmonic.ne_zero
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  obtain ⟨a0, ha0⟩ : ∃ a0 : Polynomial K, f.eval a0 ≠ 0 := by
    obtain ⟨a0, ha0⟩ := Infinite.exists_notMem_finset f.roots.toFinset
    refine ⟨a0, fun h => ha0 ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
    exact h
  set b := f.eval a0 with hb
  set d := f.natDegree with hd
  set M := ∑ i ∈ Finset.range d, (f.coeff i).natDegree with hM
  have hdeg : ∀ x : Polynomial K, M < x.natDegree → x.natDegree ≤ (f.eval x).natDegree := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
    have hcd : f.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
    have hlead : (f.coeff d * x ^ d).natDegree = (f.coeff d).natDegree + d * x.natDegree := by
      rw [Polynomial.natDegree_mul hcd (pow_ne_zero _ hx0), Polynomial.natDegree_pow]
    have hdx : x.natDegree ≤ d * x.natDegree := Nat.le_mul_of_pos_left _ hf
    have hrest : (∑ i ∈ Finset.range d, f.coeff i * x ^ i).natDegree <
        (f.coeff d * x ^ d).natDegree := by
      rw [hlead]
      have hle : (∑ i ∈ Finset.range d, f.coeff i * x ^ i).natDegree ≤
          (f.coeff d).natDegree + d * x.natDegree - 1 := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 := Polynomial.natDegree_mul_le (p := f.coeff i) (q := x ^ i)
        have h2 : (x ^ i).natDegree = i * x.natDegree := Polynomial.natDegree_pow _ _
        have h3 : (f.coeff i).natDegree ≤ M :=
          Finset.single_le_sum (f := fun i => (f.coeff i).natDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
        have h4 : (i + 1) * x.natDegree ≤ d * x.natDegree := Nat.mul_le_mul_right _ hi
        rw [add_mul, one_mul] at h4
        omega
      omega
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hrest, hlead]
    omega
  set N := a0.natDegree + M + b.natDegree + 1 with hN
  set x := a0 + b * P * Polynomial.X ^ N with hx
  have hbP : b * P ≠ 0 := mul_ne_zero ha0 hP0
  have hxdeg : x.natDegree = (b * P).natDegree + N := by
    have h1 : (b * P * Polynomial.X ^ N).natDegree = (b * P).natDegree + N :=
      Polynomial.natDegree_mul_X_pow N hbP
    rw [hx, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [h1]; omega), h1]
  obtain ⟨m, hm⟩ := Polynomial.sub_dvd_eval_sub x a0 f
  have hxa : x - a0 = b * P * Polynomial.X ^ N := by
    rw [hx]
    ring
  set w := 1 + P * Polynomial.X ^ N * m with hw
  have hfx : f.eval x = b * w := by
    have e1 : f.eval x = f.eval a0 + (x - a0) * m := by
      rw [← hm]
      ring
    rw [e1, hxa, hw, ← hb]
    ring
  have hwnu : ¬ IsUnit w := by
    intro hu
    have hw0 : w ≠ 0 := hu.ne_zero
    have h1 : (f.eval x).natDegree = b.natDegree := by
      rw [hfx, Polynomial.natDegree_mul ha0 hw0, Polynomial.natDegree_eq_zero_of_isUnit hu,
        add_zero]
    have h2 := hdeg x (by rw [hxdeg]; omega)
    rw [hxdeg] at h2
    omega
  obtain ⟨r, hrm, hri, hrw⟩ := Polynomial.exists_monic_irreducible_factor w hwnu
  have hrS : r ∈ S := ⟨hrm, hri, x, by rw [hfx]; exact Dvd.dvd.mul_left hrw b⟩
  have hrP := hPdvd r hrS
  have h1 : r ∣ 1 := by
    have e2 : (1 : Polynomial K) = w - P * Polynomial.X ^ N * m := by
      rw [hw]
      ring
    rw [e2]
    exact dvd_sub hrw (Dvd.dvd.mul_right (Dvd.dvd.mul_right hrP _) _)
  exact hri.not_isUnit (isUnit_of_dvd_one h1)

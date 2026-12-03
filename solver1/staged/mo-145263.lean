import OMAStatements.S_mo_145263

theorem OMA.solution : type_of% @OMA.S_mo_145263.main := by
  intro p q hp hq h3 hpq hgap
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
  have hmnp : ¬ (a + b + 1).Prime := hgap _ (by omega) (by omega)
  have hsum : p + q = 2 * (a + b + 1) := by omega
  have hm1 : a + b + 1 ≠ 1 := by omega
  have hmf : (a + b + 1).minFac.Prime := Nat.minFac_prime hm1
  obtain ⟨c, hc⟩ := Nat.minFac_dvd (a + b + 1)
  have hc0 : c ≠ 0 := by rintro rfl; omega
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [mul_one] at hc
    exact hmnp (hc ▸ hmf)
  have hf0 : (a + b + 1).minFac ≠ 0 := hmf.ne_zero
  rw [hsum, hc]
  have e1 := (Nat.perm_primeFactorsList_mul (a := 2) (b := (a + b + 1).minFac * c) (by norm_num)
    (Nat.mul_ne_zero hf0 hc0)).length_eq
  have e2 := (Nat.perm_primeFactorsList_mul hf0 hc0).length_eq
  rw [e1, List.length_append, e2, List.length_append, Nat.primeFactorsList_prime Nat.prime_two,
    Nat.primeFactorsList_prime hmf]
  have hne : c.primeFactorsList ≠ [] := (Nat.primeFactorsList_ne_nil c).2 (by omega)
  have hlen := List.length_pos_of_ne_nil hne
  simp only [List.length_singleton]
  omega

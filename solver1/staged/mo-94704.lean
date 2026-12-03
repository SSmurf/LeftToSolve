import OMAStatements.S_mo_94704

open OMA.S_mo_94704

namespace P94704

lemma s_zero : s 0 = 0 := by simp [s]

lemma s_step (n : ℕ) : s n = n % 10 + s (n / 10) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [s]
  · unfold s
    rw [Nat.digits_def' (show 1 < 10 by norm_num) hn, List.sum_cons]

lemma s_small (j : ℕ) (h : j < 10) : s j = j := by
  rw [s_step, Nat.div_eq_of_lt h, s_zero, Nat.mod_eq_of_lt h, add_zero]

lemma s_add (a : ℕ) : ∀ k m, m < 10 ^ k → s (a * 10 ^ k + m) = s a + s m := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have : m = 0 := by simpa using hm
    subst this
    simp [s_zero]
  | succ k ih =>
    intro m hm
    have e : a * 10 ^ (k + 1) + m = a * 10 ^ k * 10 + m := by ring
    have h1 : (a * 10 ^ k * 10 + m) % 10 = m % 10 := by omega
    have h2 : (a * 10 ^ k * 10 + m) / 10 = a * 10 ^ k + m / 10 := by omega
    have h3 : m / 10 < 10 ^ k := by
      rw [pow_succ] at hm
      omega
    rw [e, s_step (a * 10 ^ k * 10 + m), h1, h2, ih (m / 10) h3, s_step m]
    ring

end P94704

open P94704

theorem OMA.solution : type_of% @OMA.S_mo_94704.main := by
  intro t ht
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
  rw [show u + 2 - 1 = u + 1 by omega]
  have hp1 : 10 ≤ 10 ^ (u + 1) := by
    calc (10 : ℕ) = 10 ^ 1 := (pow_one 10).symm
      _ ≤ 10 ^ (u + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : 10 ^ (u + 2) = 10 ^ (u + 1) * 10 := pow_succ 10 (u + 1)
  have dbl : ∀ k n, n < 10 ^ k → s (n * (10 ^ k + 1)) = s n + s n := by
    intro k n hn
    rw [show n * (10 ^ k + 1) = n * 10 ^ k + n by ring]
    exact s_add n k n hn
  have sn : ∀ j, j < 10 → s (10 ^ (u + 1) + j) = 1 + j := by
    intro j hj
    have := s_add 1 (u + 1) j (by omega)
    rw [one_mul] at this
    rw [this, s_small 1 (by norm_num), s_small j hj]
  have key : ∀ n, 1 ≤ n → n < 10 ^ (u + 1) + 9 →
      s (n * (10 ^ (u + 1) + 1)) = s (n * (10 ^ (u + 2) + 1)) := by
    intro n hn1 hn2
    have hlt2 : n < 10 ^ (u + 2) := by omega
    rw [dbl (u + 2) n hlt2]
    by_cases hlt : n < 10 ^ (u + 1)
    · rw [dbl (u + 1) n hlt]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 10 ^ (u + 1) + j := ⟨n - 10 ^ (u + 1), by omega⟩
      have hj : j < 9 := by omega
      have e : (10 ^ (u + 1) + j) * (10 ^ (u + 1) + 1) =
          (10 ^ (u + 1) + (j + 1)) * 10 ^ (u + 1) + j := by ring
      rw [e, s_add (10 ^ (u + 1) + (j + 1)) (u + 1) j (by omega), sn (j + 1) (by omega),
        sn j (by omega), s_small j (by omega)]
      ring
  have mem : s ((10 ^ (u + 1) + 9) * (10 ^ (u + 1) + 1)) ≠
      s ((10 ^ (u + 1) + 9) * (10 ^ (u + 2) + 1)) := by
    rw [dbl (u + 2) (10 ^ (u + 1) + 9) (by omega), sn 9 (by norm_num)]
    have e : (10 ^ (u + 1) + 9) * (10 ^ (u + 1) + 1) = (10 ^ u + 1) * 10 ^ (u + 2) + 9 := by ring
    rw [e, s_add (10 ^ u + 1) (u + 2) 9 (by omega), s_small 9 (by norm_num)]
    have h11 : s (10 ^ u + 1) = 2 := by
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · simp only [pow_zero]
        exact s_small 2 (by norm_num)
      · have h10 : 1 < 10 ^ u := by
          calc (1 : ℕ) < 10 := by norm_num
            _ = 10 ^ 1 := (pow_one 10).symm
            _ ≤ 10 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := s_add 1 u 1 h10
        rw [one_mul] at this
        rw [this, s_small 1 (by norm_num)]
    rw [h11]
    norm_num
  have least : ∀ n, n ∈ {n : ℕ | 1 ≤ n ∧ s (n * (10 ^ (u + 1) + 1)) ≠ s (n * (10 ^ (u + 2) + 1))} →
      10 ^ (u + 1) + 9 ≤ n := by
    rintro n ⟨hn1, hne⟩
    by_contra hlt
    exact hne (key n hn1 (by omega))
  refine ⟨⟨⟨by omega, mem⟩, fun n hn => least n hn⟩, ?_⟩
  intro M hM
  obtain ⟨n, hn1, hnM, hne⟩ := hM (10 ^ (u + 1) + 1) (10 ^ (u + 2) + 1) (by omega) (by omega) le_rfl
  have := least n ⟨hn1, hne⟩
  omega

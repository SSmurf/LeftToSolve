import OMAStatements.S_mo_169218

namespace P169218

open OMA.S_mo_169218

def E3 : Finset (ℕ × ℕ × ℕ) := {(2, 3, 6), (2, 4, 4), (3, 3, 3)}

def E4 : Finset (ℕ × ℕ × ℕ × ℕ) :=
  {(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12), (2, 4, 5, 20),
   (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6), (3, 3, 4, 12), (3, 3, 6, 6),
   (3, 4, 4, 6), (4, 4, 4, 4)}

theorem inv_le {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : (1 : ℚ) / n ≤ 1 / m :=
  one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast h)

theorem S3_eq : S3 = ↑E3 := by
  ext ⟨a, b, c⟩
  simp only [S3, Set.mem_ofPred_eq, E3, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hab, hbc, h⟩
    have hb : 0 < b := by omega
    have hc : 0 < c := by omega
    have i1 := inv_le ha hab
    have i2 := inv_le hb hbc
    have pc : (0 : ℚ) < 1 / c := by positivity
    have hn : b * c + a * c + a * b = a * b * c := by
      have hq := h
      field_simp at hq
      exact_mod_cast (by push_cast; linear_combination hq :
        ((b * c + a * c + a * b : ℕ) : ℚ) = (a * b * c : ℕ))
    have ha3 : a ≤ 3 := by
      by_contra hcon
      push Not at hcon
      have := inv_le (by norm_num : 0 < 4) hcon
      simp only [Nat.cast_ofNat] at this
      linarith
    have hb4 : b ≤ 4 := by
      by_contra hcon
      push Not at hcon
      have := inv_le (by norm_num : 0 < 5) hcon
      simp only [Nat.cast_ofNat] at this
      interval_cases a <;> simp only [Nat.cast_ofNat, Nat.cast_one] at h i1 <;> linarith
    interval_cases a <;> interval_cases b <;> simp <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

set_option maxHeartbeats 1000000 in
theorem S4_eq : S4 = ↑E4 := by
  ext ⟨a, b, c, d⟩
  simp only [S4, Set.mem_ofPred_eq, E4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hab, hbc, hcd, h⟩
    have hb : 0 < b := by omega
    have hc : 0 < c := by omega
    have hd : 0 < d := by omega
    have i1 := inv_le ha hab
    have i2 := inv_le hb hbc
    have i3 := inv_le hc hcd
    have pd : (0 : ℚ) < 1 / d := by positivity
    have hn : b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d := by
      have hq := h
      field_simp at hq
      exact_mod_cast (by push_cast; linear_combination hq :
        ((b * c * d + a * c * d + a * b * d + a * b * c : ℕ) : ℚ) = (a * b * c * d : ℕ))
    have ha4 : a ≤ 4 := by
      by_contra hcon
      push Not at hcon
      have := inv_le (by norm_num : 0 < 5) hcon
      simp only [Nat.cast_ofNat] at this
      linarith
    have hb6 : b ≤ 6 := by
      by_contra hcon
      push Not at hcon
      have := inv_le (by norm_num : 0 < 7) hcon
      simp only [Nat.cast_ofNat] at this
      interval_cases a <;> simp only [Nat.cast_ofNat, Nat.cast_one] at h i1 <;> linarith
    have hc12 : c ≤ 12 := by
      by_contra hcon
      push Not at hcon
      have := inv_le (by norm_num : 0 < 13) hcon
      simp only [Nat.cast_ofNat] at this
      interval_cases a <;> interval_cases b <;> simp only [Nat.cast_ofNat, Nat.cast_one] at h i1 i2 <;>
        linarith
    interval_cases a <;> interval_cases b <;> interval_cases c <;> simp <;> omega
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

end P169218

/-- Bounding the smallest denominators case by case leaves a linear equation for the last one:
three solutions with three terms, fourteen with four. -/
theorem OMA.solution : type_of% @OMA.S_mo_169218.main := by
  rw [P169218.S3_eq, P169218.S4_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact ⟨by decide, by decide⟩

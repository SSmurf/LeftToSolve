import OMAStatements.S_mo_180597

namespace P180597

open OMA.S_mo_180597

/-- A Boolean test for being a cube. -/
def cubeb (j : ℕ) : Bool := (List.range (j + 1)).any fun k => k ^ 3 == j

lemma cubeb_iff (j : ℕ) : cubeb j = true ↔ ∃ k : ℕ, k ^ 3 = j := by
  unfold cubeb
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, -, hk⟩
    exact ⟨k, by simpa using hk⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_, by simp⟩
    rw [List.mem_range]
    have : k ≤ k ^ 3 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h]
      · calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 3 := Nat.pow_le_pow_right h (by norm_num)
    omega

lemma coeff_C (j : ℕ) : PowerSeries.coeff j C = if cubeb j then 1 else 0 := by
  unfold C
  rw [PowerSeries.coeff_mk]
  by_cases h : cubeb j = true
  · rw [if_pos ((cubeb_iff j).1 h), if_pos h]
  · rw [if_neg (fun h' => h ((cubeb_iff j).2 h')), if_neg h]

lemma cubeb_zero : cubeb 0 = true := by decide

/-- The coefficients of the inverse series up to degree 101. -/
def vals : List ℤ := [1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2, 3, -4, 5, -6, 7, -7, 6, -4, 1, 3, -8, 14, -21, 28, -34, 38, -40, 38, -31, 18, 2, -29, 62, -99, 139, -178, 211, -232, 234, -210, 154, -62, -70, 242, -449, 680, -917, 1135, -1303, 1386, -1344, 1136, -725, 85, 794, -1898, 3183, -4571, 5944, -7142, 7966, -8190, 7574, -5888, 2938, 1398, -7131, 14118, -22021, 30280, -38095, 44432, -48051, 47572, -41579, 28768, -8138, -20792, 57744, -101444, 149404, -197766, 241242, -273196, 285913, -271079, 220498, -127048, -14132, 204286, -439600, 709820, -997100, 1275292, -1509910, 1659008, -1675218, 1509126, -1114097, 452506, 496811]

lemma vals_rec : ∀ n ≤ 101, vals.getD n 0 = (if n = 0 then 1 else 0) -
    ∑ i ∈ Finset.range n, vals.getD i 0 * (if cubeb (n - i) then 1 else 0) := by
  decide +kernel

lemma vals_odd : ∀ n ≤ 101, (Odd (vals.getD n 0) ↔ n ∈ S) := by
  decide +kernel

lemma vals_first : (List.range 12).map (fun n => vals.getD n 0) =
    [1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2, 3] := by
  decide +kernel

lemma coeff_rec (R : PowerSeries ℤ) (hR : R * C = 1) (n : ℕ) :
    PowerSeries.coeff n R = (if n = 0 then 1 else 0) -
      ∑ i ∈ Finset.range n, PowerSeries.coeff i R * (if cubeb (n - i) then 1 else 0) := by
  have h := congrArg (PowerSeries.coeff n) hR
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at h
  simp only [coeff_C, Nat.sub_self, cubeb_zero, ↓reduceIte, mul_one] at h
  linear_combination h

lemma coeff_eq (R : PowerSeries ℤ) (hR : R * C = 1) :
    ∀ n ≤ 101, PowerSeries.coeff n R = vals.getD n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [coeff_rec R hR n, vals_rec n hn]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [ih i hi (by omega)]

lemma exists_inv : ∃ R : PowerSeries ℤ, R * C = 1 := by
  refine ⟨PowerSeries.invOfUnit C 1, ?_⟩
  rw [mul_comm]
  apply PowerSeries.mul_invOfUnit
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_C, cubeb_zero]
  simp

end P180597

/-- The constant coefficient of `C` is 1, so `C` is invertible, and comparing coefficients in
`R * C = 1` gives a recurrence that determines the coefficients of `R`; they are checked
against the computed list up to degree 101. -/
theorem OMA.solution : type_of% @OMA.S_mo_180597.main := by
  refine ⟨P180597.exists_inv, fun R hR => ⟨?_, ?_⟩⟩
  · rw [List.map_congr_left (g := fun n => P180597.vals.getD n 0)]
    · exact P180597.vals_first
    · intro a ha
      rw [List.mem_range] at ha
      exact P180597.coeff_eq R hR a (by omega)
  · intro n hn
    rw [P180597.coeff_eq R hR n hn]
    exact P180597.vals_odd n hn

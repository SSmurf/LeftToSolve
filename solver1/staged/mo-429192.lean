import OMAStatements.S_mo_429192

namespace P429192

open OMA.S_mo_429192 Complex

lemma ne1 (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by norm_cast

lemma ne2 (n : ℕ) : (n : ℂ) + 2 ≠ 0 := by norm_cast

lemma powne (n : ℕ) (s : ℂ) : ((n : ℂ) + 1) ^ s ≠ 0 := fun h =>
  ne1 n ((cpow_eq_zero_iff _ _).1 h).1

lemma summ_shift {s : ℂ} (hs : 1 < s.re) : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
  have h := Complex.summable_one_div_nat_cpow.2 hs
  have h2 := (summable_nat_add_iff 1).2 h
  simpa [Nat.cast_add, Nat.cast_one] using h2

lemma term (n : ℕ) (s : ℂ) :
    1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s - 1)) +
        1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s + 1 - 1)) =
      1 / ((n : ℂ) + 1) ^ s := by
  have h1 := ne1 n
  have h2 := ne2 n
  have h3 := powne n s
  rw [add_sub_cancel_right, cpow_sub _ _ h1, cpow_one]
  field_simp
  ring

lemma summB {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s + 1 - 1))) := by
  refine Summable.of_norm_bounded (summ_shift hs).norm (fun n => ?_)
  rw [add_sub_cancel_right]
  have h2 : (1:ℝ) ≤ ‖(n : ℂ) + 2‖ := by
    have e : ((n : ℂ) + 2) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_natCast]
    exact_mod_cast (by omega : 1 ≤ n + 2)
  simp only [norm_div, norm_one, norm_mul]
  have hX : 0 < ‖((n : ℂ) + 1) ^ s‖ := norm_pos_iff.2 (powne n s)
  apply one_div_le_one_div_of_le hX
  exact le_mul_of_one_le_left (norm_nonneg _) h2

lemma summA {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s - 1))) := by
  refine ((summ_shift hs).sub (summB hs)).congr (fun n => ?_)
  rw [← term n s]
  ring

lemma part1 (s : ℂ) (hs : 1 < s.re) : riemannZeta s = F s + F (s + 1) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, F, F, ← (summA hs).tsum_add (summB hs)]
  exact tsum_congr fun n => (term n s).symm

lemma F_two : F 2 = 1 := by
  have hs : 1 < (2:ℂ).re := by norm_num
  have hA := summA hs
  have e : ∀ n : ℕ, 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ ((2:ℂ) - 1)) =
      (fun N : ℕ => 1 / ((N : ℂ) + 1)) n - (fun N : ℕ => 1 / ((N : ℂ) + 1)) (n + 1) := by
    intro n
    have h1 := ne1 n
    have h2 := ne2 n
    have h3 : (n : ℂ) + 1 + 1 ≠ 0 := by
      have : (n : ℂ) + 1 + 1 = (n : ℂ) + 2 := by ring
      rw [this]; exact h2
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show (2:ℂ) - 1 = 1 by norm_num, cpow_one]
    field_simp
    ring
  unfold F
  apply HasSum.tsum_eq
  rw [hA.hasSum_iff_tendsto_nat]
  have hps : ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / (((i : ℂ) + 2) * ((i : ℂ) + 1) ^ ((2:ℂ) - 1)) =
      1 - 1 / ((N : ℂ) + 1) := by
    intro N
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_range_sub']
    simp
  simp_rw [hps]
  have hlim : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℂ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have := (tendsto_const_nhds (x := (1:ℂ))).sub hlim
  simpa using this

lemma part2 : ∀ n : ℕ, 2 ≤ n → F n = (-1) ^ n +
    ∑ k ∈ Finset.Ico 2 n, (-1) ^ (n + k + 1) * riemannZeta k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [F_two]
  | succ n hn ih =>
    have hre : 1 < ((n : ℂ)).re := by
      rw [Complex.natCast_re]
      exact_mod_cast (by omega : 1 < n)
    have h1 := part1 n hre
    have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
    rw [hcast, Finset.sum_Ico_succ_top hn]
    have e1 : ∀ k ∈ Finset.Ico 2 n, (-1:ℂ) ^ (n + 1 + k + 1) * riemannZeta k =
        -((-1) ^ (n + k + 1) * riemannZeta k) := by
      intro k _
      rw [show n + 1 + k + 1 = (n + k + 1) + 1 by ring, pow_succ]
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_neg_distrib]
    have e2 : (-1:ℂ) ^ (n + 1 + n + 1) = 1 := by
      rw [show n + 1 + n + 1 = 2 * (n + 1) by ring, pow_mul]
      norm_num
    rw [e2, pow_succ]
    linear_combination -h1 - ih

end P429192

/-- Termwise, `1 / ((m + 1) m^(s-1)) + 1 / ((m + 1) m^s) = 1 / m^s`, which gives the first
identity; `F 2 = 1` by telescoping, and the closed form follows by induction from
`F (n + 1) = ζ(n) - F n`. -/
theorem OMA.solution : type_of% @OMA.S_mo_429192.main :=
  ⟨P429192.part1, P429192.part2⟩

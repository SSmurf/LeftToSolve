import OMAStatements.S_oeis_a177260
import Mathlib

/-!
# Mathar's recurrence for A177260

Summing over `s` first, the double sum is `a(n) = Σ_t (-1)^t C(n-3t, t) d(n-4t)` with the
derangement numbers `d` (`a_eq`).  With `W = 1/(1+x^4)` and `u = x W` this says that `a(n)` is
the coefficient of `x^n` in `S_K = Σ_{m ≤ K} d(m) W u^m` for every `K ≥ n` (`coeff_S`).

For the operator `L f = x^2 (q f)' - (1+x^4)(1-3x^4) f`, `q = 1+x+x^4`, one has
`L (W u^m) = (1-3x^4) (m u^(m+1) + (m+1) u^(m+2) - u^m)` (`LP`), so the recurrence
`d(m+2) = (m+1)(d(m) + d(m+1))` makes `L S_K` telescope to
`(1-3x^4) (-1 + d(K+1) u^(K+1) + (K+1) d(K) u^(K+2))` (`LS`).  The recurrence for `a` is the
coefficient of `x^n` in this identity with `K = n`.
-/

namespace A177260Proof

open PowerSeries OMA.S_oeis_a177260

theorem cn (c : ℤ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem cnat (c : ℕ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem th1 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X * d⁄dX ℚ f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-! ### The double sum as a single sum over derangement numbers -/

theorem fac_div (m s t : ℕ) (hs : s ≤ m) :
    (m + t).factorial / (s.factorial * t.factorial) =
      (m + t).choose t * (s + 1).ascFactorial (m - s) := by
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  have h1 := Nat.factorial_mul_ascFactorial s (m - s)
  have e : s + (m - s) = m := by omega
  rw [e] at h1
  have h2 := Nat.add_choose_mul_factorial_mul_factorial m t
  rw [← h2, ← h1]
  ring

theorem a_eq (n : ℕ) :
    a n = ∑ t ∈ Finset.range (n / 4 + 1),
      (-1 : ℤ) ^ t * ((n - 3 * t).choose t : ℤ) * (numDerangements (n - 4 * t) : ℤ) := by
  unfold a
  rw [Finset.sum_comm' (s' := fun t => Finset.range (n - 4 * t + 1))
    (t' := Finset.range (n / 4 + 1))
    (by intro s t; simp only [Finset.mem_range]; omega)]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h4 : 4 * t ≤ n := by
    have := Finset.mem_range.mp ht
    omega
  rw [numDerangements_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ n - 4 * t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have e : n - 3 * t = (n - 4 * t) + t := by omega
  rw [e, fac_div _ _ _ hs', pow_add]
  push_cast
  ring

/-! ### The series `W = 1/(1+x^4)` -/

/-- `1/(1+x^4)`. -/
noncomputable def W : PowerSeries ℚ := expand 4 four_ne_zero (rescale (-1 : ℚ) (mk 1))

theorem hW : (1 + X ^ 4) * W = 1 := by
  have h1 : (mk 1 : PowerSeries ℚ) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℚ
  have h2 : rescale (-1 : ℚ) (mk 1) * (1 + X) = 1 := by
    have h := congrArg (rescale (-1 : ℚ)) h1
    rw [map_mul, map_sub, map_one, rescale_X, map_neg, map_one, neg_one_mul,
      sub_neg_eq_add] at h
    exact h
  have h3 := congrArg (expand 4 four_ne_zero) h2
  rw [map_mul, map_add, map_one, expand_X] at h3
  rw [W, mul_comm]
  exact h3

theorem coeff_W_pow (m i : ℕ) :
    coeff i (W ^ (m + 1)) =
      if 4 ∣ i then (-1 : ℚ) ^ (i / 4) * ((m + i / 4).choose m : ℚ) else 0 := by
  rw [W, ← map_pow, ← map_pow, mk_one_pow_eq_mk_choose_add, coeff_expand]
  split_ifs with h
  · rw [coeff_rescale, coeff_mk]
  · rfl

theorem dW : d⁄dX ℚ W = -(4 * X ^ 3 * W ^ 2) := by
  have h := congrArg (d⁄dX ℚ) hW
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero,
    derivative_X, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub] at h
  linear_combination W * h - (d⁄dX ℚ W) * hW

theorem Xdu : X * d⁄dX ℚ (X * W) = (1 - 3 * X ^ 4) * W * (X * W) := by
  rw [Derivation.leibniz, derivative_X, dW]
  simp only [smul_eq_mul]
  linear_combination (-(X * W)) * hW

theorem Xdu_pow (m : ℕ) :
    X * d⁄dX ℚ ((X * W) ^ m) = (m : PowerSeries ℚ) * ((1 - 3 * X ^ 4) * W * (X * W) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz]
    simp only [smul_eq_mul]
    push_cast
    linear_combination ((X * W) ^ m) * Xdu + (X * W) * ih

/-! ### The operator and the telescoping sum -/

/-- `L f = x^2 (q f)' - (1+x^4)(1-3x^4) f`. -/
noncomputable def Lop (f : PowerSeries ℚ) : PowerSeries ℚ :=
  X ^ 2 * d⁄dX ℚ ((1 + X + X ^ 4) * f) - (1 + X ^ 4) * (1 - 3 * X ^ 4) * f

theorem Lop_add (f g : PowerSeries ℚ) : Lop (f + g) = Lop f + Lop g := by
  unfold Lop
  rw [mul_add, map_add]
  ring

theorem Lop_nat (c : ℕ) (f : PowerSeries ℚ) :
    Lop ((c : PowerSeries ℚ) * f) = (c : PowerSeries ℚ) * Lop f := by
  unfold Lop
  have e : (1 + X + X ^ 4) * ((c : PowerSeries ℚ) * f) =
      (c : PowerSeries ℚ) * ((1 + X + X ^ 4) * f) := by ring
  rw [e, Derivation.leibniz, Derivation.map_natCast]
  simp only [smul_eq_mul]
  ring

theorem LP (m : ℕ) :
    Lop (W * (X * W) ^ m) = (1 - 3 * X ^ 4) *
      ((m : PowerSeries ℚ) * (X * W) ^ (m + 1) + ((m : PowerSeries ℚ) + 1) * (X * W) ^ (m + 2)
        - (X * W) ^ m) := by
  unfold Lop
  have e : (1 + X + X ^ 4) * (W * (X * W) ^ m) = (X * W) ^ m + (X * W) ^ (m + 1) := by
    linear_combination ((X * W) ^ m) * hW
  rw [e, map_add]
  have h1 := Xdu_pow m
  have h2 := Xdu_pow (m + 1)
  push_cast at h2
  linear_combination X * h1 + X * h2 - ((1 - 3 * X ^ 4) * (X * W) ^ m) * hW

/-- The truncated generating function. -/
noncomputable def S (K : ℕ) : PowerSeries ℚ :=
  ∑ m ∈ Finset.range (K + 1), (numDerangements m : PowerSeries ℚ) * (W * (X * W) ^ m)

theorem S_succ (K : ℕ) :
    S (K + 1) = S K + (numDerangements (K + 1) : PowerSeries ℚ) * (W * (X * W) ^ (K + 1)) := by
  unfold S
  rw [Finset.sum_range_succ]

theorem LS (K : ℕ) :
    Lop (S K) = (1 - 3 * X ^ 4) *
      (-1 + (numDerangements (K + 1) : PowerSeries ℚ) * (X * W) ^ (K + 1)
        + ((K : PowerSeries ℚ) + 1) * (numDerangements K : PowerSeries ℚ) * (X * W) ^ (K + 2)) := by
  induction K with
  | zero =>
    have e : S 0 = (numDerangements 0 : PowerSeries ℚ) * (W * (X * W) ^ 0) := by
      unfold S
      rw [Finset.sum_range_one]
    rw [e, Lop_nat, LP]
    simp only [numDerangements_zero, numDerangements_one, Nat.cast_one, Nat.cast_zero, zero_add]
    ring
  | succ K ih =>
    rw [S_succ, Lop_add, Lop_nat, ih, LP, numDerangements_add_two]
    push_cast
    ring

theorem expanded (K : ℕ) : ∃ G : PowerSeries ℚ,
    X * (X * d⁄dX ℚ (S K)) + X * (X * (S K + X * d⁄dX ℚ (S K)))
      + X * (X * (X * (X * (X * (((4 : ℤ) : PowerSeries ℚ) * S K + X * d⁄dX ℚ (S K))))))
      - S K + ((2 : ℤ) : PowerSeries ℚ) * (X * (X * (X * (X * S K))))
      + ((3 : ℤ) : PowerSeries ℚ) * (X * (X * (X * (X * (X * (X * (X * (X * S K))))))))
      + (1 - ((3 : ℤ) : PowerSeries ℚ) * X ^ 4) = X ^ (K + 1) * G := by
  refine ⟨(1 - 3 * X ^ 4) * ((numDerangements (K + 1) : PowerSeries ℚ) * W ^ (K + 1)
    + ((K : PowerSeries ℚ) + 1) * (numDerangements K : PowerSeries ℚ) * (X * W ^ (K + 2))), ?_⟩
  have h := LS K
  unfold Lop at h
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero,
    derivative_X, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub] at h
  push_cast
  linear_combination h

/-! ### Coefficients of the truncated series -/

theorem reindex (g : ℕ → ℚ) (j K : ℕ) (hj : j ≤ K)
    (hg : ∀ m, ¬ (m ≤ j ∧ 4 ∣ j - m) → g m = 0) :
    ∑ m ∈ Finset.range (K + 1), g m = ∑ t ∈ Finset.range (j / 4 + 1), g (j - 4 * t) := by
  have hinj : ∀ x ∈ Finset.range (j / 4 + 1), ∀ y ∈ Finset.range (j / 4 + 1),
      j - 4 * x = j - 4 * y → x = y := by
    intro x hx y hy hxy
    rw [Finset.mem_range] at hx hy
    omega
  rw [← Finset.sum_image hinj]
  symm
  apply Finset.sum_subset
  · intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range] at ht ⊢
    omega
  · intro m _ hm'
    apply hg
    rintro ⟨h1, h2⟩
    apply hm'
    apply Finset.mem_image.mpr
    refine ⟨(j - m) / 4, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega

theorem coeff_S (K j : ℕ) (hj : j ≤ K) : coeff j (S K) = ((a j : ℤ) : ℚ) := by
  have e : ∀ m, coeff j ((numDerangements m : PowerSeries ℚ) * (W * (X * W) ^ m)) =
      (numDerangements m : ℚ) * (if m ≤ j then
        (if 4 ∣ j - m then (-1 : ℚ) ^ ((j - m) / 4) * ((m + (j - m) / 4).choose m : ℚ) else 0)
        else 0) := by
    intro m
    have e1 : W * (X * W) ^ m = X ^ m * W ^ (m + 1) := by ring
    rw [cnat, e1, coeff_X_pow_mul']
    simp only [coeff_W_pow]
  unfold S
  rw [map_sum, Finset.sum_congr rfl (fun m _ => e m), reindex _ j K hj, a_eq]
  · push_cast
    refine Finset.sum_congr rfl fun t ht => ?_
    have h4 : 4 * t ≤ j := by
      have := Finset.mem_range.mp ht
      omega
    have e1 : (j - (j - 4 * t)) / 4 = t := by omega
    have e2 : j - 4 * t + t = j - 3 * t := by omega
    rw [if_pos (Nat.sub_le _ _), if_pos (by omega), e1, e2,
      Nat.choose_symm_of_eq_add (by omega : j - 3 * t = (j - 4 * t) + t)]
    ring
  · intro m h
    by_cases h1 : m ≤ j
    · have h2 : ¬ 4 ∣ j - m := fun h' => h ⟨h1, h'⟩
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, mul_zero]

end A177260Proof

open PowerSeries OMA.S_oeis_a177260 A177260Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a177260.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  obtain ⟨G, hG⟩ := expanded (k + 8)
  have h := congrArg (coeff (k + 8)) hG
  have c0 : coeff (k + 8) ((1 : PowerSeries ℚ) - ((3 : ℤ) : PowerSeries ℚ) * X ^ 4) = 0 := by
    rw [map_sub, cn, coeff_one, coeff_X_pow, if_neg (by omega), if_neg (by omega)]
    ring
  have cG : coeff (k + 8) (X ^ (k + 8 + 1) * G) = 0 := by
    rw [coeff_X_pow_mul', if_neg (by omega)]
  rw [cG, map_add, c0] at h
  simp only [map_add, map_sub, cn, ↓th1, coeff_succ_X_mul] at h
  rw [coeff_S (k + 8) (k + 8) le_rfl, coeff_S (k + 8) (k + 7) (by omega),
    coeff_S (k + 8) (k + 6) (by omega), coeff_S (k + 8) (k + 4) (by omega),
    coeff_S (k + 8) (k + 3) (by omega), coeff_S (k + 8) k (by omega)] at h
  have e1 : k + 8 - 1 = k + 7 := by omega
  have e2 : k + 8 - 2 = k + 6 := by omega
  have e4 : k + 8 - 4 = k + 4 := by omega
  have e5 : k + 8 - 5 = k + 3 := by omega
  have e8 : k + 8 - 8 = k := by omega
  rw [e1, e2, e4, e5, e8]
  apply Int.cast_injective (α := ℚ)
  push_cast at h ⊢
  linear_combination -h

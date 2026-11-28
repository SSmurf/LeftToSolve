import OMAStatements.S_oeis_a202856
import Mathlib

/-!
# Mathar's recurrence for A202856

`a(n) = Σ_k C(n,k) 2^(n-k) c(k)^2` says that the exponential generating function of `a` is
`A = D * E`, where `D = Σ c(k)^2 x^k / k!` and `E = exp(2x)`.  The Catalan recurrence
`(j+2) C(j+1) = 2 (2j+1) C(j)` gives `(k+2)(k+4)^2 δ(k+2) = 16 (k+1) δ(k)` for the coefficients
of `D`, which is a third order differential equation for `D` (`odeD`).  Since `E' = 2E`, it
turns into a differential equation for `A` (`transfer`), and the recurrence is the coefficient
of `x^n` in that equation.
-/

namespace A202856Proof

open PowerSeries OMA.S_oeis_a202856

theorem cn (c : ℤ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem th1 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X * d⁄dX ℚ f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem th2 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ f)) = (m : ℚ) * ((m : ℚ) - 1) * coeff m f := by
  rcases m with _ | _ | m
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · rw [coeff_X_pow_mul', if_pos (by omega)]
    have e : m + 1 + 1 - 2 = m := by omega
    rw [e, coeff_derivative, coeff_derivative]
    push_cast
    ring

theorem th3 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ f))) =
      (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * coeff m f := by
  rcases m with _ | _ | _ | m
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · rw [coeff_X_pow_mul', if_pos (by omega)]
    have e : m + 1 + 1 + 1 - 3 = m := by omega
    rw [e, coeff_derivative, coeff_derivative, coeff_derivative]
    push_cast
    ring

theorem cP (al be ga de : ℤ) (G : PowerSeries ℚ) (p : ℕ) :
    coeff p ((al : PowerSeries ℚ) * G + (be : PowerSeries ℚ) * (X * d⁄dX ℚ G) +
      (ga : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ G)) +
      (de : PowerSeries ℚ) * (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)))) =
      ((al : ℚ) + be * p + ga * (p * ((p : ℚ) - 1)) + de * (p * ((p : ℚ) - 1) * ((p : ℚ) - 2))) *
        coeff p G := by
  rw [map_add, map_add, map_add, cn, cn, cn, cn, th1, th2, th3]
  ring

theorem c_even (j : ℕ) : c (2 * j) = catalan j := by
  unfold c
  rw [if_pos (by omega)]
  congr 1
  omega

theorem c_odd (j : ℕ) : c (2 * j + 1) = 0 := by
  unfold c
  rw [if_neg (by omega)]

/-- `(j+2) C(j+1) = 2 (2j+1) C(j)`. -/
theorem cat_rec (j : ℕ) : (j + 2) * catalan (j + 1) = 2 * (2 * j + 1) * catalan j := by
  have h1 := succ_mul_catalan_eq_centralBinom (j + 1)
  have h2 := succ_mul_catalan_eq_centralBinom j
  have h3 := Nat.succ_mul_centralBinom_succ j
  have h4 : (j + 1) * ((j + 2) * catalan (j + 1)) = (j + 1) * (2 * (2 * j + 1) * catalan j) := by
    calc (j + 1) * ((j + 2) * catalan (j + 1)) = (j + 1) * (j + 1).centralBinom := by rw [← h1]
      _ = 2 * (2 * j + 1) * j.centralBinom := h3
      _ = (j + 1) * (2 * (2 * j + 1) * catalan j) := by rw [← h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) h4

/-- The recurrence for the squares of the aerated Catalan numbers. -/
theorem c_rec (k : ℕ) :
    ((k : ℚ) + 4) ^ 2 * (c (k + 2) : ℚ) ^ 2 = 16 * ((k : ℚ) + 1) ^ 2 * (c k : ℚ) ^ 2 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have e : 2 * j + 2 = 2 * (j + 1) := by ring
    rw [e, c_even, c_even]
    have h : (((j + 2) * catalan (j + 1) : ℕ) : ℚ) = ((2 * (2 * j + 1) * catalan j : ℕ) : ℚ) := by
      rw [cat_rec]
    push_cast at h ⊢
    linear_combination (4 * (((j : ℚ) + 2) * (catalan (j + 1) : ℚ) + 2 * (2 * (j : ℚ) + 1) * (catalan j : ℚ))) * h
  · have e : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by ring
    rw [e, c_odd, c_odd]
    simp

/-- The exponential generating function of `c(k)^2`. -/
noncomputable def Dser : PowerSeries ℚ := mk fun k => (c k : ℚ) ^ 2 / (k.factorial : ℚ)

/-- `exp(2x)`. -/
noncomputable def Eser : PowerSeries ℚ := mk fun k => (2 : ℚ) ^ k / (k.factorial : ℚ)

theorem dE : d⁄dX ℚ Eser = Eser + Eser := by
  ext n
  rw [coeff_derivative, map_add]
  simp only [Eser, coeff_mk, Nat.factorial_succ]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem dmul (f : PowerSeries ℚ) :
    d⁄dX ℚ (f * Eser) = (d⁄dX ℚ f + f + f) * Eser := by
  rw [Derivation.leibniz, dE, smul_eq_mul, smul_eq_mul]
  ring

/-- The differential equation of `D`. -/
theorem odeD :
    X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ Dser)) + ((7 : ℤ) : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ Dser))
      + ((9 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ Dser)
      - X * (X * (((16 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ Dser) + ((16 : ℤ) : PowerSeries ℚ) * Dser)) = 0 := by
  ext m
  rw [map_sub, map_add, map_add, cn, cn, th1, th2, th3, map_zero]
  rcases m with _ | _ | k
  · simp
  · have h1 : coeff 1 Dser = 0 := by
      simp only [Dser, coeff_mk]
      have : c 1 = 0 := c_odd 0
      rw [this]
      simp
    rw [h1]
    simp
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, map_add, cn, cn, th1]
    simp only [Dser, coeff_mk, Nat.factorial_succ]
    have h := c_rec k
    have hf : (k.factorial : ℚ) ≠ 0 := by positivity
    have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℚ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    linear_combination h

/-- The differential equation of `A = D * E`. -/
theorem transfer (D : PowerSeries ℚ)
    (hD : X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ D)) + ((7 : ℤ) : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ D))
      + ((9 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ D)
      - X * (X * (((16 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ D) + ((16 : ℤ) : PowerSeries ℚ) * D)) = 0) :
    ∀ A : PowerSeries ℚ, A = D * Eser →
    (((0 : ℤ) : PowerSeries ℚ) * A + ((9 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ A) + ((7 : ℤ) : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ A)) + ((1 : ℤ) : PowerSeries ℚ) * (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A)))) +
    X * ((((-18 : ℤ) : PowerSeries ℚ) * A + ((-28 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ A) + ((-6 : ℤ) : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ A)) + ((0 : ℤ) : PowerSeries ℚ) * (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A))))) +
    X * (X * ((((12 : ℤ) : PowerSeries ℚ) * A + ((-4 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ A) + ((0 : ℤ) : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ A)) + ((0 : ℤ) : PowerSeries ℚ) * (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A)))))) +
    X * (X * (X * ((((24 : ℤ) : PowerSeries ℚ) * A + ((0 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ A) + ((0 : ℤ) : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ A)) + ((0 : ℤ) : PowerSeries ℚ) * (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A))))))) = 0 := by
  intro A hA
  have h1 : d⁄dX ℚ A = (d⁄dX ℚ D + D + D) * Eser := by rw [hA, dmul]
  have h2 : d⁄dX ℚ (d⁄dX ℚ A) =
      (d⁄dX ℚ (d⁄dX ℚ D) + d⁄dX ℚ D + d⁄dX ℚ D + (d⁄dX ℚ D + D + D) + (d⁄dX ℚ D + D + D)) * Eser := by
    rw [h1, dmul]
    simp only [map_add]
  have h3 : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A)) =
      (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ D)) + d⁄dX ℚ (d⁄dX ℚ D) + d⁄dX ℚ (d⁄dX ℚ D)
        + (d⁄dX ℚ (d⁄dX ℚ D) + d⁄dX ℚ D + d⁄dX ℚ D) + (d⁄dX ℚ (d⁄dX ℚ D) + d⁄dX ℚ D + d⁄dX ℚ D)
        + (d⁄dX ℚ (d⁄dX ℚ D) + d⁄dX ℚ D + d⁄dX ℚ D + (d⁄dX ℚ D + D + D) + (d⁄dX ℚ D + D + D))
        + (d⁄dX ℚ (d⁄dX ℚ D) + d⁄dX ℚ D + d⁄dX ℚ D + (d⁄dX ℚ D + D + D) + (d⁄dX ℚ D + D + D))) * Eser := by
    rw [h2, dmul]
    simp only [map_add]
  rw [h3, h2, h1, hA]
  push_cast at hD ⊢
  linear_combination Eser * hD

/-- The exponential generating function of `a` is `D * E`. -/
theorem hA : (mk fun n => (a n : ℚ) / (n.factorial : ℚ)) = Dser * Eser := by
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [a, Dser, Eser, coeff_mk]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h := Nat.choose_mul_factorial_mul_factorial hk'
  have hq : ((n.choose k : ℚ)) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast h
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
  have h4 : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
  rw [← hq]
  field_simp

end A202856Proof

open PowerSeries OMA.S_oeis_a202856 A202856Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a202856.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hode := transfer Dser odeD _ hA
  have h := congrArg (coeff (k + 3)) hode
  rw [map_add, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, cP, cP, cP, cP, map_zero] at h
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e2 : k + 3 - 2 = k + 1 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e2, e3]
  simp only [coeff_mk, Nat.factorial_succ] at h
  apply Int.cast_injective (α := ℚ)
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  have h3 : ((k : ℚ) + 3) ≠ 0 := by positivity
  push_cast at h ⊢
  field_simp at h
  apply mul_left_cancel₀ h3
  linear_combination h

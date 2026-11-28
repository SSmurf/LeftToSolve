import OMAStatements.S_oeis_a025183
import Mathlib

/-!
# Mathar's recurrence for A025183, the diagonal `T(2n-1, n)` of the array A025177

Row `m + 1` of the array is the coefficient list of `Q^m (1 + X^2)` with `Q = 1 + X + X^2`
(`row`), so `a(n)` is the coefficient of `X^n` in `Q^(2n-2) (1 + X^2)`.

For every power series `G`, the coefficient of `X^n` in `X G' - n G` is zero. With
`G = R Q^(2n-7)` for an explicit polynomial `R` of degree 12 (found by solving a linear system),
`X G' - n G` equals the combination of the series `X^i Q^(2n-2-2i) (1 + X^2)`, `i = 0, …, 3`, with
the coefficients of the recurrence (times a nonzero factor). Reading off the coefficient of `X^n`
gives the claim.
-/

namespace A025177Diagonal

open PowerSeries OMA.S_oeis_a025183

theorem cX (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (X * f) = if 1 ≤ k then coeff (k - 1) f else 0 := by
  cases k with
  | zero => simp
  | succ k => simp [coeff_succ_X_mul]

theorem cX2 (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (X * (X * f)) = if 2 ≤ k then coeff (k - 2) f else 0 := by
  rcases k with _ | _ | k
  · simp
  · simp [coeff_succ_X_mul]
  · simp [coeff_succ_X_mul]

/-- The rows of the array. -/
theorem row (m : ℕ) : ∀ k : ℕ,
    coeff k ((1 + X + X ^ 2 : PowerSeries ℚ) ^ m * (1 + X ^ 2)) = ((T (m + 1) k : ℤ) : ℚ) := by
  induction m with
  | zero =>
    intro k
    have hT : T (0 + 1) k = if k = 0 ∨ k = 2 then 1 else 0 := rfl
    rw [hT, pow_zero, one_mul, map_add, coeff_one, coeff_X_pow]
    push_cast
    split_ifs <;> first | (exfalso; omega) | norm_num
  | succ m ih =>
    intro k
    have hT : T (m + 1 + 1) k = T (m + 1) k + (if 1 ≤ k then T (m + 1) (k - 1) else 0) +
        (if 2 ≤ k then T (m + 1) (k - 2) else 0) := rfl
    have e : (1 + X + X ^ 2 : PowerSeries ℚ) ^ (m + 1) * (1 + X ^ 2) =
        (1 + X + X ^ 2) ^ m * (1 + X ^ 2) + X * ((1 + X + X ^ 2) ^ m * (1 + X ^ 2)) +
        X * (X * ((1 + X + X ^ 2) ^ m * (1 + X ^ 2))) := by ring
    rw [e, map_add, map_add, cX, cX2, ih, ih, ih, hT]
    push_cast
    rfl

theorem coeff_theta (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X * d⁄dX ℚ f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem cn (c : ℤ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem cnat (c : ℕ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem D_ofNat (n : ℕ) [n.AtLeastTwo] :
    d⁄dX ℚ (no_index (OfNat.ofNat n) : PowerSeries ℚ) = 0 := by
  have h := (d⁄dX ℚ : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)).map_natCast (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The exact-derivative identity behind the recurrence. -/
theorem key (k : ℕ) :
    ∃ G : PowerSeries ℚ, X * d⁄dX ℚ G - ((k + 4 : ℕ) : PowerSeries ℚ) * G =
      ((((k : ℤ) + 2) * (9 * ((k : ℤ) + 4) * (10833 * ((k : ℤ) + 4) - 26779) * (3 * ((k : ℤ) + 4) - 4) * (3 * ((k : ℤ) + 4) - 2)) : ℤ) : PowerSeries ℚ) * ((1 + X + X ^ 2) ^ (2 * k + 6) * (1 + X ^ 2)) +
      ((((k : ℤ) + 2) * -(3 * (((k : ℤ) + 4) - 1) * (749757 * ((k : ℤ) + 4) ^ 3 + 509641 * ((k : ℤ) + 4) ^ 2 - 11324756 * ((k : ℤ) + 4) + 13648560)) : ℤ) : PowerSeries ℚ) * (X * ((1 + X + X ^ 2) ^ (2 * k + 4) * (1 + X ^ 2))) +
      ((((k : ℤ) + 2) * -(2 * (2 * ((k : ℤ) + 4) - 5) * (4152209 * ((k : ℤ) + 4) ^ 3 - 25903434 * ((k : ℤ) + 4) ^ 2 + 56589136 * ((k : ℤ) + 4) - 40818816)) : ℤ) : PowerSeries ℚ) * (X * (X * ((1 + X + X ^ 2) ^ (2 * k + 2) * (1 + X ^ 2)))) +
      ((((k : ℤ) + 2) * -(36 * (((k : ℤ) + 4) - 3) * (85207 * ((k : ℤ) + 4) - 129510) * (2 * ((k : ℤ) + 4) - 5) * (2 * ((k : ℤ) + 4) - 7)) : ℤ) : PowerSeries ℚ) * (X * (X * (X * ((1 + X + X ^ 2) ^ (2 * k + 0) * (1 + X ^ 2))))) := by
  have hDQ : d⁄dX ℚ (1 + X + X ^ 2 : PowerSeries ℚ) = 1 + 2 * X := by
    simp only [Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  have hDR : d⁄dX ℚ
      (292491 * X ^ 12 * (k : PowerSeries ℚ) ^ 4 + 2981853 * X ^ 12 * (k : PowerSeries ℚ) ^ 3 +
      10893186 * X ^ 12 * (k : PowerSeries ℚ) ^ 2 + 16966152 * X ^ 12 * (k : PowerSeries ℚ) +
      9534528 * X ^ 12 + 1657449 * X ^ 11 * (k : PowerSeries ℚ) ^ 4 + 16897167 * X ^ 11 * (k :
      PowerSeries ℚ) ^ 3 + 61728054 * X ^ 11 * (k : PowerSeries ℚ) ^ 2 + 96141528 * X ^ 11 * (k :
      PowerSeries ℚ) + 54028992 * X ^ 11 + 5979816 * X ^ 10 * (k : PowerSeries ℚ) ^ 4 + 61265652 *
      X ^ 10 * (k : PowerSeries ℚ) ^ 3 + 224988564 * X ^ 10 * (k : PowerSeries ℚ) ^ 2 + 352071048
      * X ^ 10 * (k : PowerSeries ℚ) + 198636000 * X ^ 10 + 14188950 * X ^ 9 * (k : PowerSeries ℚ)
      ^ 4 + 142609248 * X ^ 9 * (k : PowerSeries ℚ) ^ 3 + 516303108 * X ^ 9 * (k : PowerSeries ℚ)
      ^ 2 + 799244568 * X ^ 9 * (k : PowerSeries ℚ) + 447127488 * X ^ 9 + 26731095 * X ^ 8 * (k :
      PowerSeries ℚ) ^ 4 + 265271059 * X ^ 8 * (k : PowerSeries ℚ) ^ 3 + 953940990 * X ^ 8 * (k :
      PowerSeries ℚ) ^ 2 + 1473270008 * X ^ 8 * (k : PowerSeries ℚ) + 824265312 * X ^ 8 + 39050374
      * X ^ 7 * (k : PowerSeries ℚ) ^ 4 + 376418936 * X ^ 7 * (k : PowerSeries ℚ) ^ 3 + 1325008172
      * X ^ 7 * (k : PowerSeries ℚ) ^ 2 + 2015729512 * X ^ 7 * (k : PowerSeries ℚ) + 1115026752 *
      X ^ 7 + 42927576 * X ^ 6 * (k : PowerSeries ℚ) ^ 4 + 415646820 * X ^ 6 * (k : PowerSeries ℚ)
      ^ 3 + 1470283686 * X ^ 6 * (k : PowerSeries ℚ) ^ 2 + 2250587676 * X ^ 6 * (k : PowerSeries
      ℚ) + 1252483776 * X ^ 6 + 39599821 * X ^ 5 * (k : PowerSeries ℚ) ^ 4 + 375507059 * X ^ 5 *
      (k : PowerSeries ℚ) ^ 3 + 1305147812 * X ^ 5 * (k : PowerSeries ℚ) ^ 2 + 1971474868 * X ^ 5
      * (k : PowerSeries ℚ) + 1085945952 * X ^ 5 + 22537334 * X ^ 4 * (k : PowerSeries ℚ) ^ 4 +
      228088930 * X ^ 4 * (k : PowerSeries ℚ) ^ 3 + 830610424 * X ^ 4 * (k : PowerSeries ℚ) ^ 2 +
      1300887464 * X ^ 4 * (k : PowerSeries ℚ) + 737557152 * X ^ 4 + 9187908 * X ^ 3 * (k :
      PowerSeries ℚ) ^ 4 + 101664840 * X ^ 3 * (k : PowerSeries ℚ) ^ 3 + 388169610 * X ^ 3 * (k :
      PowerSeries ℚ) ^ 2 + 625255932 * X ^ 3 * (k : PowerSeries ℚ) + 361200528 * X ^ 3 - 223945 *
      X ^ 2 * (k : PowerSeries ℚ) ^ 4 + 11140887 * X ^ 2 * (k : PowerSeries ℚ) ^ 3 + 71891590 * X
      ^ 2 * (k : PowerSeries ℚ) ^ 2 + 146661240 * X ^ 2 * (k : PowerSeries ℚ) + 97484640 * X ^ 2 -
      3893040 * X * (k : PowerSeries ℚ) ^ 4 - 25505322 * X * (k : PowerSeries ℚ) ^ 3 - 60127986 *
      X * (k : PowerSeries ℚ) ^ 2 - 59341404 * X * (k : PowerSeries ℚ) - 19924800 * X - 877473 *
      (k : PowerSeries ℚ) ^ 4 - 8360577 * (k : PowerSeries ℚ) ^ 3 - 29055780 * (k : PowerSeries ℚ)
      ^ 2 - 43607196 * (k : PowerSeries ℚ) - 23836320) =
        3509892 * X ^ 11 * (k : PowerSeries ℚ) ^ 4 + 35782236 * X ^ 11 * (k : PowerSeries ℚ) ^ 3 +
        130718232 * X ^ 11 * (k : PowerSeries ℚ) ^ 2 + 203593824 * X ^ 11 * (k : PowerSeries ℚ) +
        114414336 * X ^ 11 + 18231939 * X ^ 10 * (k : PowerSeries ℚ) ^ 4 + 185868837 * X ^ 10 * (k
        : PowerSeries ℚ) ^ 3 + 679008594 * X ^ 10 * (k : PowerSeries ℚ) ^ 2 + 1057556808 * X ^ 10
        * (k : PowerSeries ℚ) + 594318912 * X ^ 10 + 59798160 * X ^ 9 * (k : PowerSeries ℚ) ^ 4 +
        612656520 * X ^ 9 * (k : PowerSeries ℚ) ^ 3 + 2249885640 * X ^ 9 * (k : PowerSeries ℚ) ^ 2
        + 3520710480 * X ^ 9 * (k : PowerSeries ℚ) + 1986360000 * X ^ 9 + 127700550 * X ^ 8 * (k :
        PowerSeries ℚ) ^ 4 + 1283483232 * X ^ 8 * (k : PowerSeries ℚ) ^ 3 + 4646727972 * X ^ 8 *
        (k : PowerSeries ℚ) ^ 2 + 7193201112 * X ^ 8 * (k : PowerSeries ℚ) + 4024147392 * X ^ 8 +
        213848760 * X ^ 7 * (k : PowerSeries ℚ) ^ 4 + 2122168472 * X ^ 7 * (k : PowerSeries ℚ) ^ 3
        + 7631527920 * X ^ 7 * (k : PowerSeries ℚ) ^ 2 + 11786160064 * X ^ 7 * (k : PowerSeries ℚ)
        + 6594122496 * X ^ 7 + 273352618 * X ^ 6 * (k : PowerSeries ℚ) ^ 4 + 2634932552 * X ^ 6 *
        (k : PowerSeries ℚ) ^ 3 + 9275057204 * X ^ 6 * (k : PowerSeries ℚ) ^ 2 + 14110106584 * X ^
        6 * (k : PowerSeries ℚ) + 7805187264 * X ^ 6 + 257565456 * X ^ 5 * (k : PowerSeries ℚ) ^ 4
        + 2493880920 * X ^ 5 * (k : PowerSeries ℚ) ^ 3 + 8821702116 * X ^ 5 * (k : PowerSeries ℚ)
        ^ 2 + 13503526056 * X ^ 5 * (k : PowerSeries ℚ) + 7514902656 * X ^ 5 + 197999105 * X ^ 4 *
        (k : PowerSeries ℚ) ^ 4 + 1877535295 * X ^ 4 * (k : PowerSeries ℚ) ^ 3 + 6525739060 * X ^
        4 * (k : PowerSeries ℚ) ^ 2 + 9857374340 * X ^ 4 * (k : PowerSeries ℚ) + 5429729760 * X ^
        4 + 90149336 * X ^ 3 * (k : PowerSeries ℚ) ^ 4 + 912355720 * X ^ 3 * (k : PowerSeries ℚ) ^
        3 + 3322441696 * X ^ 3 * (k : PowerSeries ℚ) ^ 2 + 5203549856 * X ^ 3 * (k : PowerSeries
        ℚ) + 2950228608 * X ^ 3 + 27563724 * X ^ 2 * (k : PowerSeries ℚ) ^ 4 + 304994520 * X ^ 2 *
        (k : PowerSeries ℚ) ^ 3 + 1164508830 * X ^ 2 * (k : PowerSeries ℚ) ^ 2 + 1875767796 * X ^
        2 * (k : PowerSeries ℚ) + 1083601584 * X ^ 2 - 447890 * X * (k : PowerSeries ℚ) ^ 4 +
        22281774 * X * (k : PowerSeries ℚ) ^ 3 + 143783180 * X * (k : PowerSeries ℚ) ^ 2 +
        293322480 * X * (k : PowerSeries ℚ) + 194969280 * X - 3893040 * (k : PowerSeries ℚ) ^ 4 -
        25505322 * (k : PowerSeries ℚ) ^ 3 - 60127986 * (k : PowerSeries ℚ) ^ 2 - 59341404 * (k :
        PowerSeries ℚ) - 19924800 := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, smul_eq_mul,
      nsmul_eq_mul, D_ofNat, Derivation.map_natCast, derivative_X, Nat.reduceSub, pow_one,
      Nat.cast_ofNat]
    ring
  refine ⟨
      (292491 * X ^ 12 * (k : PowerSeries ℚ) ^ 4 + 2981853 * X ^ 12 * (k : PowerSeries ℚ) ^ 3 +
      10893186 * X ^ 12 * (k : PowerSeries ℚ) ^ 2 + 16966152 * X ^ 12 * (k : PowerSeries ℚ) +
      9534528 * X ^ 12 + 1657449 * X ^ 11 * (k : PowerSeries ℚ) ^ 4 + 16897167 * X ^ 11 * (k :
      PowerSeries ℚ) ^ 3 + 61728054 * X ^ 11 * (k : PowerSeries ℚ) ^ 2 + 96141528 * X ^ 11 * (k :
      PowerSeries ℚ) + 54028992 * X ^ 11 + 5979816 * X ^ 10 * (k : PowerSeries ℚ) ^ 4 + 61265652 *
      X ^ 10 * (k : PowerSeries ℚ) ^ 3 + 224988564 * X ^ 10 * (k : PowerSeries ℚ) ^ 2 + 352071048
      * X ^ 10 * (k : PowerSeries ℚ) + 198636000 * X ^ 10 + 14188950 * X ^ 9 * (k : PowerSeries ℚ)
      ^ 4 + 142609248 * X ^ 9 * (k : PowerSeries ℚ) ^ 3 + 516303108 * X ^ 9 * (k : PowerSeries ℚ)
      ^ 2 + 799244568 * X ^ 9 * (k : PowerSeries ℚ) + 447127488 * X ^ 9 + 26731095 * X ^ 8 * (k :
      PowerSeries ℚ) ^ 4 + 265271059 * X ^ 8 * (k : PowerSeries ℚ) ^ 3 + 953940990 * X ^ 8 * (k :
      PowerSeries ℚ) ^ 2 + 1473270008 * X ^ 8 * (k : PowerSeries ℚ) + 824265312 * X ^ 8 + 39050374
      * X ^ 7 * (k : PowerSeries ℚ) ^ 4 + 376418936 * X ^ 7 * (k : PowerSeries ℚ) ^ 3 + 1325008172
      * X ^ 7 * (k : PowerSeries ℚ) ^ 2 + 2015729512 * X ^ 7 * (k : PowerSeries ℚ) + 1115026752 *
      X ^ 7 + 42927576 * X ^ 6 * (k : PowerSeries ℚ) ^ 4 + 415646820 * X ^ 6 * (k : PowerSeries ℚ)
      ^ 3 + 1470283686 * X ^ 6 * (k : PowerSeries ℚ) ^ 2 + 2250587676 * X ^ 6 * (k : PowerSeries
      ℚ) + 1252483776 * X ^ 6 + 39599821 * X ^ 5 * (k : PowerSeries ℚ) ^ 4 + 375507059 * X ^ 5 *
      (k : PowerSeries ℚ) ^ 3 + 1305147812 * X ^ 5 * (k : PowerSeries ℚ) ^ 2 + 1971474868 * X ^ 5
      * (k : PowerSeries ℚ) + 1085945952 * X ^ 5 + 22537334 * X ^ 4 * (k : PowerSeries ℚ) ^ 4 +
      228088930 * X ^ 4 * (k : PowerSeries ℚ) ^ 3 + 830610424 * X ^ 4 * (k : PowerSeries ℚ) ^ 2 +
      1300887464 * X ^ 4 * (k : PowerSeries ℚ) + 737557152 * X ^ 4 + 9187908 * X ^ 3 * (k :
      PowerSeries ℚ) ^ 4 + 101664840 * X ^ 3 * (k : PowerSeries ℚ) ^ 3 + 388169610 * X ^ 3 * (k :
      PowerSeries ℚ) ^ 2 + 625255932 * X ^ 3 * (k : PowerSeries ℚ) + 361200528 * X ^ 3 - 223945 *
      X ^ 2 * (k : PowerSeries ℚ) ^ 4 + 11140887 * X ^ 2 * (k : PowerSeries ℚ) ^ 3 + 71891590 * X
      ^ 2 * (k : PowerSeries ℚ) ^ 2 + 146661240 * X ^ 2 * (k : PowerSeries ℚ) + 97484640 * X ^ 2 -
      3893040 * X * (k : PowerSeries ℚ) ^ 4 - 25505322 * X * (k : PowerSeries ℚ) ^ 3 - 60127986 *
      X * (k : PowerSeries ℚ) ^ 2 - 59341404 * X * (k : PowerSeries ℚ) - 19924800 * X - 877473 *
      (k : PowerSeries ℚ) ^ 4 - 8360577 * (k : PowerSeries ℚ) ^ 3 - 29055780 * (k : PowerSeries ℚ)
      ^ 2 - 43607196 * (k : PowerSeries ℚ) - 23836320) * (1 + X + X ^ 2) ^ (2 * k + 1), ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz_pow, hDR, hDQ]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

end A025177Diagonal

open PowerSeries OMA.S_oeis_a025183 A025177Diagonal in
theorem OMA.solution : type_of% @OMA.S_oeis_a025183.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have ha : ∀ j : ℕ, ((a (j + 1) : ℤ) : ℚ) =
      coeff (j + 1) ((1 + X + X ^ 2 : PowerSeries ℚ) ^ (2 * j) * (1 + X ^ 2)) := by
    intro j
    rw [row]
    rfl
  obtain ⟨G, hG⟩ := key k
  have h := congrArg (coeff (k + 3 + 1)) hG
  rw [map_sub, coeff_theta, cnat, sub_self, map_add, map_add, map_add, cn, cn, cn, cn,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_succ_X_mul] at h
  have h3 : ((a (k + 3 + 1) : ℤ) : ℚ) =
      coeff (k + 3 + 1) ((1 + X + X ^ 2 : PowerSeries ℚ) ^ (2 * k + 6) * (1 + X ^ 2)) := ha (k + 3)
  have h2 : ((a (k + 2 + 1) : ℤ) : ℚ) =
      coeff (k + 2 + 1) ((1 + X + X ^ 2 : PowerSeries ℚ) ^ (2 * k + 4) * (1 + X ^ 2)) := ha (k + 2)
  have h1 : ((a (k + 1 + 1) : ℤ) : ℚ) =
      coeff (k + 1 + 1) ((1 + X + X ^ 2 : PowerSeries ℚ) ^ (2 * k + 2) * (1 + X ^ 2)) := ha (k + 1)
  have h0 : ((a (k + 0 + 1) : ℤ) : ℚ) =
      coeff (k + 0 + 1) ((1 + X + X ^ 2 : PowerSeries ℚ) ^ (2 * k + 0) * (1 + X ^ 2)) := ha k
  rw [← h3, ← h2, ← h1, ← h0] at h
  have e1 : k + 4 - 1 = k + 2 + 1 := by omega
  have e2 : k + 4 - 2 = k + 1 + 1 := by omega
  have e3 : k + 4 - 3 = k + 0 + 1 := by omega
  rw [e1, e2, e3]
  apply Int.cast_injective (α := ℚ)
  push_cast
  push_cast at h
  have hmu : ((k : ℚ) + 2 : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hmu
  linear_combination -h

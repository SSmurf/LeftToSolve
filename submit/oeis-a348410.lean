import OMAStatements.S_oeis_a348410
import Mathlib

/-!
# Mathar's recurrence for A348410

With `E = 1 / ((1 - X) (1 - X^2))`, the binomial sum `a(n)` is the coefficient of `X^n` in `E^n`
(`ha`): `1 / (1 - X)^n` has the coefficients `binomial(n-1+m, n-1)`, and `1 / (1 - X^2)^n` is its
expansion by `X ↦ X^2`.

For every power series `G`, the coefficient of `X^n` in `X G' - n G` is zero. With `G = R E^n` for
an explicit polynomial `R` of degree 16 (found by solving a linear system), `X G' - n G` equals
the combination of the series `X^i E^(n-i)`, `i = 0, …, 4`, with the coefficients of the
recurrence times `(n-2)(n-3)(n-4)`. Reading off the coefficient of `X^n` gives the claim.
-/

namespace A348410Proof

open PowerSeries OMA.S_oeis_a348410

theorem evsum (h : ℕ → ℚ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (if 2 ∣ j then h j else 0) =
      ∑ k ∈ Finset.range (n / 2 + 1), h (2 * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have e1 : (2 * m + 1) / 2 = m := by omega
      have e2 : 2 * m / 2 = m := by omega
      have e3 : ¬ 2 ∣ 2 * m + 1 := by omega
      rw [e1, e2, if_neg e3, add_zero]
    · have e1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have e2 : (2 * m + 1) / 2 = m := by omega
      have e3 : 2 ∣ 2 * m + 1 + 1 := by omega
      have e4 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [e1, e2, if_pos e3, Finset.sum_range_succ _ (m + 1), e4]

theorem hE0 :
    (mk 1 * expand 2 two_ne_zero (mk 1) : PowerSeries ℚ) * ((1 - X) * (1 - X ^ 2)) = 1 := by
  have h1 : (mk 1 : PowerSeries ℚ) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℚ
  have h2 : expand 2 two_ne_zero (mk 1 : PowerSeries ℚ) * (1 - X ^ 2) = 1 := by
    have h := congrArg (expand 2 two_ne_zero) h1
    rwa [map_mul, map_sub, map_one, expand_X] at h
  linear_combination (expand 2 two_ne_zero (mk 1) * (1 - X ^ 2)) * h1 + h2

theorem coeffE (d m : ℕ) :
    coeff m ((mk 1 * expand 2 two_ne_zero (mk 1) : PowerSeries ℚ) ^ (d + 1)) =
      ∑ k ∈ Finset.range (m / 2 + 1),
        ((d + (m - 2 * k)).choose d : ℚ) * ((d + k).choose d : ℚ) := by
  have h := evsum (fun j => ((d + (m - j)).choose d : ℚ) * ((d + j / 2).choose d : ℚ)) m
  rw [mul_pow, ← map_pow, mk_one_pow_eq_mk_choose_add, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_expand, coeff_mk, ite_mul, zero_mul]
  simp only [mul_comm] at h ⊢
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.mul_div_cancel k two_pos]

theorem ha (d : ℕ) : ((a (d + 1) : ℕ) : ℚ) =
    coeff (d + 1) ((mk 1 * expand 2 two_ne_zero (mk 1) : PowerSeries ℚ) ^ (d + 1)) := by
  rw [coeffE]
  unfold a
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : 2 * k ≤ d + 1 := by
    have := Finset.mem_range.mp hk
    omega
  have e1 : 2 * (d + 1) - 2 * k - 1 = d + (d + 1 - 2 * k) := by omega
  have e2 : d + 1 + k - 1 = d + k := by omega
  rw [e1, e2, ← Nat.choose_symm_add (a := d) (b := d + 1 - 2 * k),
    ← Nat.choose_symm_add (a := d) (b := k)]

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
/-- The polynomial certificate: `R`, its derivative `R'`, and the polynomial identity. -/
theorem cert (k : ℕ) : ∃ R R' : PowerSeries ℚ, d⁄dX ℚ R = R' ∧
    X * R' * ((1 - X) * (1 - X ^ 2)) + ((k : PowerSeries ℚ) + 5) * X * R * (1 + 2 * X - 3 * X ^ 2)
      - ((k : PowerSeries ℚ) + 5) * R * ((1 - X) * (1 - X ^ 2)) =
      ((1 - X) * (1 - X ^ 2)) * (
        ((((k : PowerSeries ℚ) + 1) * ((k : PowerSeries ℚ) + 2) * ((k : PowerSeries ℚ) + 3)) * (7168 * ((k : PowerSeries ℚ) + 5) * (2 * ((k : PowerSeries ℚ) + 5) - 1) * (((k : PowerSeries ℚ) + 5) - 1))) * (X * ((1 - X) * (1 - X ^ 2))) ^ 0 +
        ((((k : PowerSeries ℚ) + 1) * ((k : PowerSeries ℚ) + 2) * ((k : PowerSeries ℚ) + 3)) * -(64 * (((k : PowerSeries ℚ) + 5) - 1) * (1759 * ((k : PowerSeries ℚ) + 5) ^ 2 - 5294 * ((k : PowerSeries ℚ) + 5) + 5112))) * (X * ((1 - X) * (1 - X ^ 2))) ^ 1 +
        ((((k : PowerSeries ℚ) + 1) * ((k : PowerSeries ℚ) + 2) * ((k : PowerSeries ℚ) + 3)) * (12 * (7561 * ((k : PowerSeries ℚ) + 5) ^ 3 - 75690 * ((k : PowerSeries ℚ) + 5) ^ 2 + 165271 * ((k : PowerSeries ℚ) + 5) - 101070))) * (X * ((1 - X) * (1 - X ^ 2))) ^ 2 +
        ((((k : PowerSeries ℚ) + 1) * ((k : PowerSeries ℚ) + 2) * ((k : PowerSeries ℚ) + 3)) * (5 * (110593 * ((k : PowerSeries ℚ) + 5) ^ 3 - 743946 * ((k : PowerSeries ℚ) + 5) ^ 2 + 1659971 * ((k : PowerSeries ℚ) + 5) - 1232778))) * (X * ((1 - X) * (1 - X ^ 2))) ^ 3 +
        ((((k : PowerSeries ℚ) + 1) * ((k : PowerSeries ℚ) + 2) * ((k : PowerSeries ℚ) + 3)) * (2680 * (4 * ((k : PowerSeries ℚ) + 5) - 15) * (2 * ((k : PowerSeries ℚ) + 5) - 7) * (4 * ((k : PowerSeries ℚ) + 5) - 13))) * (X * ((1 - X) * (1 - X ^ 2))) ^ 4) := by
  refine ⟨
      -21440 * X ^ 16 * (k : PowerSeries ℚ) ^ 5 - 203680 * X ^ 16 * (k : PowerSeries ℚ) ^ 4 -
      754420 * X ^ 16 * (k : PowerSeries ℚ) ^ 3 - 1366130 * X ^ 16 * (k : PowerSeries ℚ) ^ 2 -
      1212030 * X ^ 16 * (k : PowerSeries ℚ) - 422100 * X ^ 16 + 91120 * X ^ 15 * (k : PowerSeries
      ℚ) ^ 5 + 864300 * X ^ 15 * (k : PowerSeries ℚ) ^ 4 + 3195230 * X ^ 15 * (k : PowerSeries ℚ)
      ^ 3 + 5772720 * X ^ 15 * (k : PowerSeries ℚ) ^ 2 + 5107410 * X ^ 15 * (k : PowerSeries ℚ) +
      1772820 * X ^ 15 - 49580 * X ^ 14 * (k : PowerSeries ℚ) ^ 5 - 472685 * X ^ 14 * (k :
      PowerSeries ℚ) ^ 4 - 1756740 * X ^ 14 * (k : PowerSeries ℚ) ^ 3 - 3189535 * X ^ 14 * (k :
      PowerSeries ℚ) ^ 2 - 2832760 * X ^ 14 * (k : PowerSeries ℚ) - 984900 * X ^ 14 - 307865 * X ^
      13 * (k : PowerSeries ℚ) ^ 5 - 2894735 * X ^ 13 * (k : PowerSeries ℚ) ^ 4 - 10595715 * X ^
      13 * (k : PowerSeries ℚ) ^ 3 - 18937885 * X ^ 13 * (k : PowerSeries ℚ) ^ 2 - 16569100 * X ^
      13 * (k : PowerSeries ℚ) - 5688300 * X ^ 13 + 333690 * X ^ 12 * (k : PowerSeries ℚ) ^ 5 +
      2738665 * X ^ 12 * (k : PowerSeries ℚ) ^ 4 + 8091770 * X ^ 12 * (k : PowerSeries ℚ) ^ 3 +
      10103225 * X ^ 12 * (k : PowerSeries ℚ) ^ 2 + 4424170 * X ^ 12 * (k : PowerSeries ℚ) + 76080
      * X ^ 12 + 683135 * X ^ 11 * (k : PowerSeries ℚ) ^ 5 + 7675015 * X ^ 11 * (k : PowerSeries
      ℚ) ^ 4 + 34166995 * X ^ 11 * (k : PowerSeries ℚ) ^ 3 + 74765945 * X ^ 11 * (k : PowerSeries
      ℚ) ^ 2 + 79250190 * X ^ 11 * (k : PowerSeries ℚ) + 31691520 * X ^ 11 - 913920 * X ^ 10 * (k
      : PowerSeries ℚ) ^ 5 - 8544430 * X ^ 10 * (k : PowerSeries ℚ) ^ 4 - 31132160 * X ^ 10 * (k :
      PowerSeries ℚ) ^ 3 - 55491290 * X ^ 10 * (k : PowerSeries ℚ) ^ 2 - 48496240 * X ^ 10 * (k :
      PowerSeries ℚ) - 16619160 * X ^ 10 - 1121390 * X ^ 9 * (k : PowerSeries ℚ) ^ 5 - 14448090 *
      X ^ 9 * (k : PowerSeries ℚ) ^ 4 - 71566490 * X ^ 9 * (k : PowerSeries ℚ) ^ 3 - 169482030 * X
      ^ 9 * (k : PowerSeries ℚ) ^ 2 - 189783080 * X ^ 9 * (k : PowerSeries ℚ) - 78508680 * X ^ 9 +
      1823432 * X ^ 8 * (k : PowerSeries ℚ) ^ 5 + 20269686 * X ^ 8 * (k : PowerSeries ℚ) ^ 4 +
      89458796 * X ^ 8 * (k : PowerSeries ℚ) ^ 3 + 194474316 * X ^ 8 * (k : PowerSeries ℚ) ^ 2 +
      205080854 * X ^ 8 * (k : PowerSeries ℚ) + 81687420 * X ^ 8 + 815738 * X ^ 7 * (k :
      PowerSeries ℚ) ^ 5 + 11131526 * X ^ 7 * (k : PowerSeries ℚ) ^ 4 + 56596056 * X ^ 7 * (k :
      PowerSeries ℚ) ^ 3 + 134885926 * X ^ 7 * (k : PowerSeries ℚ) ^ 2 + 150404398 * X ^ 7 * (k :
      PowerSeries ℚ) + 61750500 * X ^ 7 - 2045448 * X ^ 6 * (k : PowerSeries ℚ) ^ 5 - 24346245 * X
      ^ 6 * (k : PowerSeries ℚ) ^ 4 - 113554280 * X ^ 6 * (k : PowerSeries ℚ) ^ 3 - 257178615 * X
      ^ 6 * (k : PowerSeries ℚ) ^ 2 - 278825032 * X ^ 6 * (k : PowerSeries ℚ) - 112907940 * X ^ 6
      + 92791 * X ^ 5 * (k : PowerSeries ℚ) ^ 5 + 937897 * X ^ 5 * (k : PowerSeries ℚ) ^ 4 +
      4928685 * X ^ 5 * (k : PowerSeries ℚ) ^ 3 + 14637515 * X ^ 5 * (k : PowerSeries ℚ) ^ 2 +
      20619764 * X ^ 5 * (k : PowerSeries ℚ) + 10081908 * X ^ 5 + 1035678 * X ^ 4 * (k :
      PowerSeries ℚ) ^ 5 + 12339393 * X ^ 4 * (k : PowerSeries ℚ) ^ 4 + 56999790 * X ^ 4 * (k :
      PowerSeries ℚ) ^ 3 + 126825645 * X ^ 4 * (k : PowerSeries ℚ) ^ 2 + 134600382 * X ^ 4 * (k :
      PowerSeries ℚ) + 53466792 * X ^ 4 - 351769 * X ^ 3 * (k : PowerSeries ℚ) ^ 5 - 4506105 * X ^
      3 * (k : PowerSeries ℚ) ^ 4 - 22834841 * X ^ 3 * (k : PowerSeries ℚ) ^ 3 - 56139471 * X ^ 3
      * (k : PowerSeries ℚ) ^ 2 - 65308302 * X ^ 3 * (k : PowerSeries ℚ) - 27849336 * X ^ 3 -
      148076 * X ^ 2 * (k : PowerSeries ℚ) ^ 5 - 1572832 * X ^ 2 * (k : PowerSeries ℚ) ^ 4 -
      6205876 * X ^ 2 * (k : PowerSeries ℚ) ^ 3 - 11202896 * X ^ 2 * (k : PowerSeries ℚ) ^ 2 -
      9169680 * X ^ 2 * (k : PowerSeries ℚ) - 2747904 * X ^ 2 + 98240 * X * (k : PowerSeries ℚ) ^
      5 + 1240192 * X * (k : PowerSeries ℚ) ^ 4 + 6110080 * X * (k : PowerSeries ℚ) ^ 3 + 14497280
      * X * (k : PowerSeries ℚ) ^ 2 + 16278720 * X * (k : PowerSeries ℚ) + 6749568 * X - 14336 *
      (k : PowerSeries ℚ) ^ 5 - 207872 * (k : PowerSeries ℚ) ^ 4 - 1146880 * (k : PowerSeries ℚ) ^
      3 - 2974720 * (k : PowerSeries ℚ) ^ 2 - 3569664 * (k : PowerSeries ℚ) - 1548288,
      -343040 * X ^ 15 * (k : PowerSeries ℚ) ^ 5 - 3258880 * X ^ 15 * (k : PowerSeries ℚ) ^ 4 -
      12070720 * X ^ 15 * (k : PowerSeries ℚ) ^ 3 - 21858080 * X ^ 15 * (k : PowerSeries ℚ) ^ 2 -
      19392480 * X ^ 15 * (k : PowerSeries ℚ) - 6753600 * X ^ 15 + 1366800 * X ^ 14 * (k :
      PowerSeries ℚ) ^ 5 + 12964500 * X ^ 14 * (k : PowerSeries ℚ) ^ 4 + 47928450 * X ^ 14 * (k :
      PowerSeries ℚ) ^ 3 + 86590800 * X ^ 14 * (k : PowerSeries ℚ) ^ 2 + 76611150 * X ^ 14 * (k :
      PowerSeries ℚ) + 26592300 * X ^ 14 - 694120 * X ^ 13 * (k : PowerSeries ℚ) ^ 5 - 6617590 * X
      ^ 13 * (k : PowerSeries ℚ) ^ 4 - 24594360 * X ^ 13 * (k : PowerSeries ℚ) ^ 3 - 44653490 * X
      ^ 13 * (k : PowerSeries ℚ) ^ 2 - 39658640 * X ^ 13 * (k : PowerSeries ℚ) - 13788600 * X ^ 13
      - 4002245 * X ^ 12 * (k : PowerSeries ℚ) ^ 5 - 37631555 * X ^ 12 * (k : PowerSeries ℚ) ^ 4 -
      137744295 * X ^ 12 * (k : PowerSeries ℚ) ^ 3 - 246192505 * X ^ 12 * (k : PowerSeries ℚ) ^ 2
      - 215398300 * X ^ 12 * (k : PowerSeries ℚ) - 73947900 * X ^ 12 + 4004280 * X ^ 11 * (k :
      PowerSeries ℚ) ^ 5 + 32863980 * X ^ 11 * (k : PowerSeries ℚ) ^ 4 + 97101240 * X ^ 11 * (k :
      PowerSeries ℚ) ^ 3 + 121238700 * X ^ 11 * (k : PowerSeries ℚ) ^ 2 + 53090040 * X ^ 11 * (k :
      PowerSeries ℚ) + 912960 * X ^ 11 + 7514485 * X ^ 10 * (k : PowerSeries ℚ) ^ 5 + 84425165 * X
      ^ 10 * (k : PowerSeries ℚ) ^ 4 + 375836945 * X ^ 10 * (k : PowerSeries ℚ) ^ 3 + 822425395 *
      X ^ 10 * (k : PowerSeries ℚ) ^ 2 + 871752090 * X ^ 10 * (k : PowerSeries ℚ) + 348606720 * X
      ^ 10 - 9139200 * X ^ 9 * (k : PowerSeries ℚ) ^ 5 - 85444300 * X ^ 9 * (k : PowerSeries ℚ) ^
      4 - 311321600 * X ^ 9 * (k : PowerSeries ℚ) ^ 3 - 554912900 * X ^ 9 * (k : PowerSeries ℚ) ^
      2 - 484962400 * X ^ 9 * (k : PowerSeries ℚ) - 166191600 * X ^ 9 - 10092510 * X ^ 8 * (k :
      PowerSeries ℚ) ^ 5 - 130032810 * X ^ 8 * (k : PowerSeries ℚ) ^ 4 - 644098410 * X ^ 8 * (k :
      PowerSeries ℚ) ^ 3 - 1525338270 * X ^ 8 * (k : PowerSeries ℚ) ^ 2 - 1708047720 * X ^ 8 * (k
      : PowerSeries ℚ) - 706578120 * X ^ 8 + 14587456 * X ^ 7 * (k : PowerSeries ℚ) ^ 5 +
      162157488 * X ^ 7 * (k : PowerSeries ℚ) ^ 4 + 715670368 * X ^ 7 * (k : PowerSeries ℚ) ^ 3 +
      1555794528 * X ^ 7 * (k : PowerSeries ℚ) ^ 2 + 1640646832 * X ^ 7 * (k : PowerSeries ℚ) +
      653499360 * X ^ 7 + 5710166 * X ^ 6 * (k : PowerSeries ℚ) ^ 5 + 77920682 * X ^ 6 * (k :
      PowerSeries ℚ) ^ 4 + 396172392 * X ^ 6 * (k : PowerSeries ℚ) ^ 3 + 944201482 * X ^ 6 * (k :
      PowerSeries ℚ) ^ 2 + 1052830786 * X ^ 6 * (k : PowerSeries ℚ) + 432253500 * X ^ 6 - 12272688
      * X ^ 5 * (k : PowerSeries ℚ) ^ 5 - 146077470 * X ^ 5 * (k : PowerSeries ℚ) ^ 4 - 681325680
      * X ^ 5 * (k : PowerSeries ℚ) ^ 3 - 1543071690 * X ^ 5 * (k : PowerSeries ℚ) ^ 2 -
      1672950192 * X ^ 5 * (k : PowerSeries ℚ) - 677447640 * X ^ 5 + 463955 * X ^ 4 * (k :
      PowerSeries ℚ) ^ 5 + 4689485 * X ^ 4 * (k : PowerSeries ℚ) ^ 4 + 24643425 * X ^ 4 * (k :
      PowerSeries ℚ) ^ 3 + 73187575 * X ^ 4 * (k : PowerSeries ℚ) ^ 2 + 103098820 * X ^ 4 * (k :
      PowerSeries ℚ) + 50409540 * X ^ 4 + 4142712 * X ^ 3 * (k : PowerSeries ℚ) ^ 5 + 49357572 * X
      ^ 3 * (k : PowerSeries ℚ) ^ 4 + 227999160 * X ^ 3 * (k : PowerSeries ℚ) ^ 3 + 507302580 * X
      ^ 3 * (k : PowerSeries ℚ) ^ 2 + 538401528 * X ^ 3 * (k : PowerSeries ℚ) + 213867168 * X ^ 3
      - 1055307 * X ^ 2 * (k : PowerSeries ℚ) ^ 5 - 13518315 * X ^ 2 * (k : PowerSeries ℚ) ^ 4 -
      68504523 * X ^ 2 * (k : PowerSeries ℚ) ^ 3 - 168418413 * X ^ 2 * (k : PowerSeries ℚ) ^ 2 -
      195924906 * X ^ 2 * (k : PowerSeries ℚ) - 83548008 * X ^ 2 - 296152 * X * (k : PowerSeries
      ℚ) ^ 5 - 3145664 * X * (k : PowerSeries ℚ) ^ 4 - 12411752 * X * (k : PowerSeries ℚ) ^ 3 -
      22405792 * X * (k : PowerSeries ℚ) ^ 2 - 18339360 * X * (k : PowerSeries ℚ) - 5495808 * X +
      98240 * (k : PowerSeries ℚ) ^ 5 + 1240192 * (k : PowerSeries ℚ) ^ 4 + 6110080 * (k :
      PowerSeries ℚ) ^ 3 + 14497280 * (k : PowerSeries ℚ) ^ 2 + 16278720 * (k : PowerSeries ℚ) +
      6749568, ?_, ?_⟩
  · simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, smul_eq_mul,
      nsmul_eq_mul, D_ofNat, Derivation.map_natCast, derivative_X, Nat.reduceSub, pow_one,
      Nat.cast_ofNat]
    ring
  · ring

/-- The exact-derivative identity behind the recurrence. -/
theorem key (E : PowerSeries ℚ) (hE : E * ((1 - X) * (1 - X ^ 2)) = 1) (k : ℕ) :
    ∃ G : PowerSeries ℚ, X * d⁄dX ℚ G - ((k + 5 : ℕ) : PowerSeries ℚ) * G =
      (((((k : ℤ) + 1) * ((k : ℤ) + 2) * ((k : ℤ) + 3)) * (7168 * ((k : ℤ) + 5) * (2 * ((k : ℤ) + 5) - 1) * (((k : ℤ) + 5) - 1)) : ℤ) : PowerSeries ℚ) * (E ^ (k + 5)) +
      (((((k : ℤ) + 1) * ((k : ℤ) + 2) * ((k : ℤ) + 3)) * -(64 * (((k : ℤ) + 5) - 1) * (1759 * ((k : ℤ) + 5) ^ 2 - 5294 * ((k : ℤ) + 5) + 5112)) : ℤ) : PowerSeries ℚ) * (X * (E ^ (k + 4))) +
      (((((k : ℤ) + 1) * ((k : ℤ) + 2) * ((k : ℤ) + 3)) * (12 * (7561 * ((k : ℤ) + 5) ^ 3 - 75690 * ((k : ℤ) + 5) ^ 2 + 165271 * ((k : ℤ) + 5) - 101070)) : ℤ) : PowerSeries ℚ) * (X * (X * (E ^ (k + 3)))) +
      (((((k : ℤ) + 1) * ((k : ℤ) + 2) * ((k : ℤ) + 3)) * (5 * (110593 * ((k : ℤ) + 5) ^ 3 - 743946 * ((k : ℤ) + 5) ^ 2 + 1659971 * ((k : ℤ) + 5) - 1232778)) : ℤ) : PowerSeries ℚ) * (X * (X * (X * (E ^ (k + 2))))) +
      (((((k : ℤ) + 1) * ((k : ℤ) + 2) * ((k : ℤ) + 3)) * (2680 * (4 * ((k : ℤ) + 5) - 15) * (2 * ((k : ℤ) + 5) - 7) * (4 * ((k : ℤ) + 5) - 13)) : ℤ) : PowerSeries ℚ) * (X * (X * (X * (X * (E ^ (k + 1)))))) := by
  have hDE : d⁄dX ℚ E = E ^ 2 * (1 + 2 * X - 3 * X ^ 2) := by
    have h := congrArg (d⁄dX ℚ) hE
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      derivative_X, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h
    linear_combination E * h - (d⁄dX ℚ E) * hE
  obtain ⟨R, R', hDR, hB⟩ := cert k
  refine ⟨R * E ^ (k + 5), ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz_pow, hDR, hDE]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  linear_combination (E ^ (k + 6)) * hB + (-(X * R' - ((k : PowerSeries ℚ) + 5) * R) * E ^ (k + 5) +
      ((((k : PowerSeries ℚ) + 1) * ((k : PowerSeries ℚ) + 2) * ((k : PowerSeries ℚ) + 3)) * (7168 * ((k : PowerSeries ℚ) + 5) * (2 * ((k : PowerSeries ℚ) + 5) - 1) * (((k : PowerSeries ℚ) + 5) - 1))) * X ^ 0 * E ^ (k + 5) * (1) +
      ((((k : PowerSeries ℚ) + 1) * ((k : PowerSeries ℚ) + 2) * ((k : PowerSeries ℚ) + 3)) * -(64 * (((k : PowerSeries ℚ) + 5) - 1) * (1759 * ((k : PowerSeries ℚ) + 5) ^ 2 - 5294 * ((k : PowerSeries ℚ) + 5) + 5112))) * X ^ 1 * E ^ (k + 4) * (1 + (E * ((1 - X) * (1 - X ^ 2))) ^ 1) +
      ((((k : PowerSeries ℚ) + 1) * ((k : PowerSeries ℚ) + 2) * ((k : PowerSeries ℚ) + 3)) * (12 * (7561 * ((k : PowerSeries ℚ) + 5) ^ 3 - 75690 * ((k : PowerSeries ℚ) + 5) ^ 2 + 165271 * ((k : PowerSeries ℚ) + 5) - 101070))) * X ^ 2 * E ^ (k + 3) * (1 + (E * ((1 - X) * (1 - X ^ 2))) ^ 1 + (E * ((1 - X) * (1 - X ^ 2))) ^ 2) +
      ((((k : PowerSeries ℚ) + 1) * ((k : PowerSeries ℚ) + 2) * ((k : PowerSeries ℚ) + 3)) * (5 * (110593 * ((k : PowerSeries ℚ) + 5) ^ 3 - 743946 * ((k : PowerSeries ℚ) + 5) ^ 2 + 1659971 * ((k : PowerSeries ℚ) + 5) - 1232778))) * X ^ 3 * E ^ (k + 2) * (1 + (E * ((1 - X) * (1 - X ^ 2))) ^ 1 + (E * ((1 - X) * (1 - X ^ 2))) ^ 2 + (E * ((1 - X) * (1 - X ^ 2))) ^ 3) +
      ((((k : PowerSeries ℚ) + 1) * ((k : PowerSeries ℚ) + 2) * ((k : PowerSeries ℚ) + 3)) * (2680 * (4 * ((k : PowerSeries ℚ) + 5) - 15) * (2 * ((k : PowerSeries ℚ) + 5) - 7) * (4 * ((k : PowerSeries ℚ) + 5) - 13))) * X ^ 4 * E ^ (k + 1) * (1 + (E * ((1 - X) * (1 - X ^ 2))) ^ 1 + (E * ((1 - X) * (1 - X ^ 2))) ^ 2 + (E * ((1 - X) * (1 - X ^ 2))) ^ 3 + (E * ((1 - X) * (1 - X ^ 2))) ^ 4)) * hE

end A348410Proof

open PowerSeries OMA.S_oeis_a348410 A348410Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a348410.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  obtain ⟨G, hG⟩ := key _ hE0 k
  have h := congrArg (coeff (k + 5)) hG
  rw [map_sub, coeff_theta, cnat, sub_self, map_add, map_add, map_add, map_add, cn, cn, cn, cn, cn,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul] at h
  have h0 : ((a (k + 5) : ℕ) : ℚ) = coeff (k + 5)
      ((mk 1 * expand 2 two_ne_zero (mk 1) : PowerSeries ℚ) ^ (k + 5)) := ha (k + 4)
  have h1 : ((a (k + 4) : ℕ) : ℚ) = coeff (k + 4)
      ((mk 1 * expand 2 two_ne_zero (mk 1) : PowerSeries ℚ) ^ (k + 4)) := ha (k + 3)
  have h2 : ((a (k + 3) : ℕ) : ℚ) = coeff (k + 3)
      ((mk 1 * expand 2 two_ne_zero (mk 1) : PowerSeries ℚ) ^ (k + 3)) := ha (k + 2)
  have h3 : ((a (k + 2) : ℕ) : ℚ) = coeff (k + 2)
      ((mk 1 * expand 2 two_ne_zero (mk 1) : PowerSeries ℚ) ^ (k + 2)) := ha (k + 1)
  have h4 : ((a (k + 1) : ℕ) : ℚ) = coeff (k + 1)
      ((mk 1 * expand 2 two_ne_zero (mk 1) : PowerSeries ℚ) ^ (k + 1)) := ha (k + 0)
  rw [← h0, ← h1, ← h2, ← h3, ← h4] at h
  have e1 : k + 5 - 1 = k + 4 := by omega
  have e2 : k + 5 - 2 = k + 3 := by omega
  have e3 : k + 5 - 3 = k + 2 := by omega
  have e4 : k + 5 - 4 = k + 1 := by omega
  rw [e1, e2, e3, e4]
  apply Int.cast_injective (α := ℚ)
  push_cast
  push_cast at h
  have hmu : (((k : ℚ) + 1) * ((k : ℚ) + 2) * ((k : ℚ) + 3) : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hmu
  linear_combination -h

import OMAStatements.S_mo_360317
import Mathlib

namespace OMA.S_mo_360317.Proof

open Finset Filter OMA.S_mo_360317

theorem density_pos (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : 0 < density s := by
  unfold density
  refine Finset.prod_pos fun p hp => ?_
  have h1 : (1 : ℝ) < p := by exact_mod_cast (hs p hp).one_lt
  exact div_pos (by linarith) (by linarith)

theorem modulus_pos (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : 0 < modulus s := by
  unfold modulus
  refine Finset.prod_pos fun p hp => ?_
  exact_mod_cast (hs p hp).pos

theorem part1 (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (h2 : 2 ∈ s) :
    quarter s = modulus s * density s * 2 ^ s.card / 4 := by
  have hsum : ∑ t ∈ s.powerset.erase ∅, (∏ p ∈ t, weightA p) * ∏ p ∈ s \ t, weightB p =
      ∏ p ∈ s, (weightA p + weightB p) := by
    rw [Finset.prod_add, ← Finset.add_sum_erase s.powerset _ (Finset.empty_mem_powerset s)]
    have h0 : (∏ p ∈ (∅ : Finset ℕ), weightA p) * ∏ p ∈ s \ ∅, weightB p = 0 := by
      rw [Finset.sdiff_empty, Finset.prod_eq_zero h2 (by simp [weightB]), mul_zero]
    rw [h0, zero_add]
  have hD := density_pos s hs
  have hprod : ∏ p ∈ s, (weightA p + weightB p) = 2 ^ s.card / density s := by
    rw [eq_div_iff hD.ne']
    unfold density
    rw [← Finset.prod_mul_distrib, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast (hs p hp).one_lt
    have h3 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h4 : (p : ℝ) ≠ 0 := by linarith
    unfold weightA weightB
    field_simp
    ring
  unfold quarter
  rw [hsum, hprod]
  field_simp

theorem part3 (c : ℝ) (hc : c ≤ 0) (h : ℝ) (hh : 1 ≤ h) :
    primesFor h c = ∅ ∧ quarter (primesFor h c) = 0 ∧
      quarter (primesFor h c) < modulus (primesFor h c) * h * density (primesFor h c) := by
  have h1 : h ^ c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh hc
  have h2 : ⌊h ^ c⌋₊ ≤ 1 := Nat.floor_le_one_of_le_one h1
  have he : primesFor h c = ∅ := by
    unfold primesFor
    have h3 : ⌊h ^ c⌋₊ = 0 ∨ ⌊h ^ c⌋₊ = 1 := by omega
    rcases h3 with e | e
    · rw [e]; exact Nat.primesLE_zero
    · rw [e]; exact Nat.primesLE_one
  rw [he]
  refine ⟨rfl, ?_, ?_⟩
  · simp [quarter]
  · simp [quarter, modulus, density]
    linarith

theorem growth (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4 * ((n : ℝ) + 1) ^ K < 2 ^ (Nat.primeCounting n) := by
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε : 0 < Real.log 2 ^ 2 / (2 * (K : ℝ) + 4) := by positivity
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hev := ht.eventually (gt_mem_nhds hε)
  filter_upwards [hev, eventually_ge_atTop 2] with n hn hn2
  simp only [Function.comp_apply, one_mul, add_zero] at hn
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  set L := Real.log (n : ℝ) with hL
  set M := Real.log ((n : ℝ) + 1) with hM
  set a := Real.log 2 with ha'
  have haL : a ≤ L := Real.log_le_log (by norm_num) hn2'
  have hML : M ≤ 2 * L := by
    have : M ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hLL : (2 * (K : ℝ) + 4) * L ^ 2 < n * a ^ 2 := by
    rw [div_lt_div_iff₀ hnpos (by positivity)] at hn
    linarith
  have hψ1 := Chebyshev.psi_ge n
  have hψ2 := Chebyshev.psi_le_primeCounting_mul_log n
  have hPL : (n : ℝ) * a - M ≤ (Nat.primeCounting n : ℝ) * L := le_trans hψ1 hψ2
  have hLpos : 0 < L := lt_of_lt_of_le ha haL
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hgoal : 2 * a + K * M < (Nat.primeCounting n : ℝ) * a := by
    by_contra hcon
    rw [not_lt] at hcon
    have e1 : (Nat.primeCounting n : ℝ) * a * L ≤ (2 * a + K * M) * L :=
      mul_le_mul_of_nonneg_right hcon hLpos.le
    have e2 : (2 * a + K * M) * L ≤ (2 * L + K * (2 * L)) * L := by
      apply mul_le_mul_of_nonneg_right _ hLpos.le
      have := mul_le_mul_of_nonneg_left hML hK
      linarith
    have e3 : a * ((n : ℝ) * a - M) ≤ a * ((Nat.primeCounting n : ℝ) * L) :=
      mul_le_mul_of_nonneg_left hPL ha.le
    have e4 : a * M ≤ L * (2 * L) := mul_le_mul haL hML (by
      rw [hM]; exact Real.log_nonneg (by linarith)) hLpos.le
    nlinarith [e1, e2, e3, e4]
  have hlog : Real.log (4 * ((n : ℝ) + 1) ^ K) < Real.log (2 ^ (Nat.primeCounting n)) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have h4 : Real.log 4 = 2 * a := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
      exact ha'.symm
    rw [h4]
    exact hgoal
  exact (Real.log_lt_log_iff (by positivity) (by positivity)).1 hlog

theorem part2 (c : ℝ) (hc0 : 0 < c) :
    ∀ᶠ h : ℝ in atTop,
      modulus (primesFor h c) * h * density (primesFor h c) < quarter (primesFor h c) := by
  set K := ⌈1 / c⌉₊ with hK
  have hcK : 1 ≤ c * K := by
    have := Nat.le_ceil (1 / c)
    have h2 : c * (1 / c) ≤ c * K := mul_le_mul_of_nonneg_left this hc0.le
    rwa [mul_one_div_cancel hc0.ne'] at h2
  have htend : Tendsto (fun h : ℝ => ⌊h ^ c⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hc0)
  filter_upwards [htend.eventually (growth K), htend.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with h hg hn2 hh1
  have hs : ∀ p ∈ primesFor h c, Nat.Prime p := fun p hp => Nat.prime_of_mem_primesLE hp
  have h2 : 2 ∈ primesFor h c := Nat.mem_primesLE.2 ⟨hn2, Nat.prime_two⟩
  rw [part1 _ hs h2]
  have hcard : (primesFor h c).card = Nat.primeCounting ⌊h ^ c⌋₊ :=
    Nat.primesLE_card_eq_primeCounting _
  rw [hcard]
  have hM := modulus_pos _ hs
  have hD := density_pos _ hs
  have hh0 : (0 : ℝ) ≤ h := by linarith
  have hle : h ≤ ((⌊h ^ c⌋₊ : ℝ) + 1) ^ K := by
    calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
      _ ≤ h ^ (c * K) := Real.rpow_le_rpow_of_exponent_le hh1 hcK
      _ = (h ^ c) ^ K := by rw [Real.rpow_mul hh0, Real.rpow_natCast]
      _ ≤ ((⌊h ^ c⌋₊ : ℝ) + 1) ^ K :=
        pow_le_pow_left₀ (Real.rpow_nonneg hh0 c) (Nat.lt_floor_add_one _).le K
  have h4 : 4 * h < 2 ^ (Nat.primeCounting ⌊h ^ c⌋₊) := by linarith
  have := mul_pos (mul_pos hM hD) (sub_pos.2 h4)
  nlinarith [this]

end OMA.S_mo_360317.Proof

open OMA.S_mo_360317.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_360317.main :=
  ⟨part1, fun c hc0 _ => part2 c hc0, part3⟩

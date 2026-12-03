import Mathlib
import FormalConjectures.Kourovka.«1_40»
import FormalConjectures.LittProblems.«1»
import FormalConjectures.Paper.Kurepa
import FormalConjectures.Paper.LatinSquare
set_option maxHeartbeats 40000

-- BEGIN Kourovka.1.40.kourovka_1_40.R1
section

-- Reduction Kourovka.1.40.kourovka_1_40.R1 of Kourovka problem 1.40 (Kemkhadze): if a group is the
-- product of two normal Engel subgroups (nilsubgroups), is it an Engel group?
-- Credit: @marcusbuffett
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- This is a classical slice, not progress on the problem itself. H1 is the case where H and K
-- meet inside the centre of G, which includes the direct product case H ∩ K = 1. There the
-- multiplication map H × K → G/(H ∩ K) is a surjective homomorphism, Engel commutators are
-- computed componentwise in H × K, so G/(H ∩ K) is Engel, and a central kernel adds one more
-- commutator step. H2, the case where H ∩ K is not central, carries the whole open difficulty
-- (the analogue of Fitting's theorem for Engel groups).

namespace OMA.R_Kourovka_1_40_kourovka_1_40_R1

open Kourovka.«1.40»

/-- The product of two normal Engel subgroups that meet inside the centre is Engel. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G),
    H.Normal → K.Normal → IsEngelGroup H → IsEngelGroup K → H ⊔ K = ⊤ →
    H ⊓ K ≤ Subgroup.center G → IsEngelGroup G

/-- The product of two normal Engel subgroups whose intersection is not central is Engel (open). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G),
    H.Normal → K.Normal → IsEngelGroup H → IsEngelGroup K → H ⊔ K = ⊤ →
    ¬ H ⊓ K ≤ Subgroup.center G → IsEngelGroup G
end OMA.R_Kourovka_1_40_kourovka_1_40_R1
end
-- STEP Kourovka.1.40.kourovka_1_40.R1.H1
example : OMA.R_Kourovka_1_40_kourovka_1_40_R1.H1 := by
  unfold OMA.R_Kourovka_1_40_kourovka_1_40_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Kourovka.1.40.kourovka_1_40.R1.H1
-- END Kourovka.1.40.kourovka_1_40.R1

-- BEGIN Kurepa.kurepa_conjecture.R1
section

-- Reduction Kurepa.kurepa_conjecture.R1 of Kurepa's conjecture
-- Credit: @Miura-KR
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Kurepa's conjecture: a finite check up to `50000` and the open core for larger primes

`!n = 0! + 1! + ⋯ + (n-1)!`. By `Kurepa.kurepa_conjecture.prime_reduction` (proved in the source
file) it suffices to treat primes `p > 2`. We split them by size.

* `H1` (a finite check): `(!n) % n ≠ 0` for every `2 < n ≤ 50000`. It is stated for all `n`, not
  only primes, so its proof needs no primality test: a single pass `i = 0, 1, …, 50000` carrying
  `i!` and `!i` modulo `lcm(1, …, 50000)` (which every such `n` divides) and testing `!i mod i`
  at each step. A kernel `decide` of this pass takes about 20 seconds; a checked proof of the step
  is ready and will be sent once this reduction is merged.
* `H2` (open core): `(!p) % p ≠ 0` for every prime `p > 50000`.

`main` is `H1 → H2 → target`, and `lossless` shows the target implies both, so nothing is lost.

Status. Computations have verified the conjecture for all `p < 2^34` (Andrejić–Tatarevic, Math.
Comp. 85 (2016)) and `p < 2^40` (Andrejić–Bostan–Tatarevic, Inform. Process. Lett. 2021). Claimed
proofs by Barsky–Benzaghou (2004) and by Abramov (arXiv:2209.12677) were withdrawn. The source
file kernel-checks `n < 50`; `H1` extends the kernel-checked range to `n ≤ 50000`.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R1

open Kurepa

/-- Kurepa's congruence holds for every `n` with `2 < n ≤ 50000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 50000 → left_factorial n % n ≠ 0

/-- Kurepa's congruence holds for every prime `p > 50000`. -/
def H2 : Prop :=
  ∀ p : ℕ, 50000 < p → p.Prime → left_factorial p % p ≠ 0
end OMA.R_Kurepa_kurepa_conjecture_R1
end
-- STEP Kurepa.kurepa_conjecture.R1.H1
example : OMA.R_Kurepa_kurepa_conjecture_R1.H1 := by
  unfold OMA.R_Kurepa_kurepa_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Kurepa.kurepa_conjecture.R1.H1
-- END Kurepa.kurepa_conjecture.R1

-- BEGIN Kurepa.kurepa_conjecture.variants.prime.R1
section

-- Reduction Kurepa.kurepa_conjecture.variants.prime.R1 of Kurepa's conjecture — prime
-- Credit: @Miura-KR
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Kurepa's conjecture for primes: a finite check up to `50000` and the open core for larger primes

`!n = 0! + 1! + ⋯ + (n-1)!`. The target is the prime case `p > 2`, which by
`Kurepa.kurepa_conjecture.prime_reduction` is equivalent to the full conjecture. We split the
primes by size. `H1` and `H2` are word for word those of `Kurepa.kurepa_conjecture.R1`.

* `H1` (a finite check): `(!n) % n ≠ 0` for every `2 < n ≤ 50000`. It is stated for all `n`, not
  only primes, so its proof needs no primality test: a single pass `i = 0, 1, …, 50000` carrying
  `i!` and `!i` modulo `lcm(1, …, 50000)` (which every such `n` divides) and testing `!i mod i`
  at each step. A kernel `decide` of this pass takes about 20 seconds; a checked proof of the step
  is ready and will be sent once this reduction is merged.
* `H2` (open core): `(!p) % p ≠ 0` for every prime `p > 50000`.

`main` is `H1 → H2 → target`, and `lossless` shows the target implies both, so nothing is lost.

Status. Computations have verified the conjecture for all `p < 2^34` (Andrejić–Tatarevic, Math.
Comp. 85 (2016)) and `p < 2^40` (Andrejić–Bostan–Tatarevic, Inform. Process. Lett. 2021). Claimed
proofs by Barsky–Benzaghou (2004) and by Abramov (arXiv:2209.12677) were withdrawn. The source
file kernel-checks `n < 50`; `H1` extends the kernel-checked range to `n ≤ 50000`.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1

open Kurepa

/-- Kurepa's congruence holds for every `n` with `2 < n ≤ 50000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 50000 → left_factorial n % n ≠ 0

/-- Kurepa's congruence holds for every prime `p > 50000`. -/
def H2 : Prop :=
  ∀ p : ℕ, 50000 < p → p.Prime → left_factorial p % p ≠ 0
end OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1
end
-- STEP Kurepa.kurepa_conjecture.variants.prime.R1.H1
example : OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1.H1 := by
  unfold OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Kurepa.kurepa_conjecture.variants.prime.R1.H1
-- END Kurepa.kurepa_conjecture.variants.prime.R1

-- BEGIN LamLitt.lam_litt.variants.omega_integrality_implies_algebraicity.R1
section

-- Reduction LamLitt.lam_litt.variants.omega_integrality_implies_algebraicity.R1
-- Credit: @GiridhariPradeep

/-!
# Lam–Litt, ω-integrality implies bounded denominators: split by the order of the ODE

* `H1` (order zero, proved below as a test of the setup and also provable on its own):
  for `n = 0` the equation reads `f · q(z) = p(z)` with `q(0) ≠ 0`, so `f` is a rational
  power series, and its coefficients have bounded denominators without any use of `ω`.
* `H2` (open core): the case of order `n + 1 ≥ 1`.
-/

namespace OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1

open PowerSeries LamLitt

/-- Order zero: the solution is a rational power series, so it has bounded denominators. -/
def H1 : Prop :=
  ∀ (f : PowerSeries ℚ) (g : MvRatFunc (Fin 1) ℚ), IsSolutionOfAlgebraicODE 0 f g →
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N

/-- Order at least one, under the ω-integrality hypothesis (the open core). -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 2)) ℚ),
    IsSolutionOfAlgebraicODE (n + 1) f g → ∀ ω : Nat.Primes → ℤ,
    omegaSuperlinear ω → omegaIntegral ω (PowerSeries.coeff · f) →
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N
end OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1
end
-- STEP LamLitt.lam_litt.variants.omega_integrality_implies_algebraicity.R1.H1
example : OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1.H1 := by
  unfold OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LamLitt.lam_litt.variants.omega_integrality_implies_algebraicity.R1.H1
-- END LamLitt.lam_litt.variants.omega_integrality_implies_algebraicity.R1

-- BEGIN LatinSquare.growthRateZn.R1
section

-- Credit: @marcusbuffett
namespace OMA.R_LatinSquare_growthRateZn_R1
open LatinSquare Real Filter
open scoped Topology

/-- Eberhard–Manners–Mrazović's enumeration of transversals in odd cyclic groups. -/
def H1 : Prop := Tendsto (fun k : ℕ ↦ let n := 2*k+1; (z n : ℝ) / ((n.factorial : ℝ)^2 / (n : ℝ)^(n-1))) atTop (𝓝 (exp (-(1/2))))

/-- The logarithm of the factorial normalization, divided by the order, tends to minus one. -/
def H2 : Prop := Tendsto (fun n : ℕ ↦ (log (n.factorial : ℝ) -
  ((n : ℝ)-1)*log n) / n) atTop (𝓝 (-1))
end OMA.R_LatinSquare_growthRateZn_R1
end
-- STEP LatinSquare.growthRateZn.R1.H2
example : OMA.R_LatinSquare_growthRateZn_R1.H2 := by
  unfold OMA.R_LatinSquare_growthRateZn_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.growthRateZn.R1.H2
-- END LatinSquare.growthRateZn.R1

-- BEGIN LatinSquare.latinSquareNearTransversal.R1
section

-- Reduction LatinSquare.latinSquareNearTransversal.R1 of the Brualdi-Stein near-transversal conjecture
-- Credit: @marcusbuffett

/-!
# Near transversals: Cayley tables of odd-order groups, and the open rest

Brualdi's conjecture (Conjecture 5.1 of Wanless's survey): every Latin square has a near
transversal, `n - 1` cells in distinct rows and columns with distinct symbols.

* `H1` (classical, provable): Latin squares of odd order isotopic to the Cayley table of a group,
  `h (L i j) = f i * g j` for bijections `f g h : Fin n ≃ G`. Squaring is a bijection of a group
  of odd order, so the cells `(i, g⁻¹ (f i))` form a full transversal (Euler; the easy half of
  Hall-Paige), and any `n - 1` of them form a near transversal.
* `H2` (open): all other Latin squares, of even order or not isotopic to a group table.

This is the classical case of the conjecture, not progress on it.
-/

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R1

/-- Classical: an odd-order Latin square isotopic to a group Cayley table has a near transversal. -/
def H1 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (L : LatinSquare n),
    (∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G), ∀ i j, h (L.mat i j) = f i * g j) →
      ∃ ρ σ, IsNearTransversal L ρ σ

/-- Open: every other Latin square has a near transversal. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : LatinSquare n),
    ¬ (Odd n ∧
      ∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G), ∀ i j, h (L.mat i j) = f i * g j) →
      ∃ ρ σ, IsNearTransversal L ρ σ
end OMA.R_LatinSquare_latinSquareNearTransversal_R1
end
-- STEP LatinSquare.latinSquareNearTransversal.R1.H1
example : OMA.R_LatinSquare_latinSquareNearTransversal_R1.H1 := by
  unfold OMA.R_LatinSquare_latinSquareNearTransversal_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.latinSquareNearTransversal.R1.H1
-- END LatinSquare.latinSquareNearTransversal.R1

-- BEGIN LatinSquare.numTransversalsZn.R1
section

-- Credit: @marcusbuffett. @MechaNuggan also noted the logarithmic rate and diagonal in the desk notes.
namespace OMA.R_LatinSquare_numTransversalsZn_R1
open LatinSquare Filter Set
open scoped Topology

/-- The logarithmic growth-rate conclusion of Eberhard, Manners and Mrazović. -/
def H1 : Prop := Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2*k+1) *
  Real.log (z (2*k+1) / (2*k+1).factorial)) atTop (𝓝 (-1))

/-- The diagonal is a transversal in odd order, while negation is not. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → 0 < z n ∧ z n < n.factorial

/-- A convergent sequence strictly inside the open unit interval, with interior
limit, has a uniform positive distance from both endpoints. -/
def H3 : Prop := ∀ (u : ℕ → ℝ) (x : ℝ), Tendsto u atTop (𝓝 x) → x ∈ Ioo 0 1 →
  (∀ n ≥ 1, u n ∈ Ioo 0 1) →
  ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ a < b ∧ ∀ n ≥ 1, u n ∈ Icc a b
end OMA.R_LatinSquare_numTransversalsZn_R1
end
-- STEP LatinSquare.numTransversalsZn.R1.H2
example : OMA.R_LatinSquare_numTransversalsZn_R1.H2 := by
  unfold OMA.R_LatinSquare_numTransversalsZn_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.numTransversalsZn.R1.H2
-- STEP LatinSquare.numTransversalsZn.R1.H3
example : OMA.R_LatinSquare_numTransversalsZn_R1.H3 := by
  unfold OMA.R_LatinSquare_numTransversalsZn_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.numTransversalsZn.R1.H3
-- END LatinSquare.numTransversalsZn.R1

-- BEGIN LatinSquare.numTransversalsZn.R1.H1.R1
section

/-!
Relate the odd-order logarithmic rate to the complete-mapping version of
Eberhard, Manners and Mrazović, Theorem 1.2. H1 is the same estimate as
Green97.green_97.variants.eberhard_manners_mrazovic.R1.H1.
H2 identifies the two finite counts before taking any limit.

The Stirling calculation is adapted from @caa1982's proof of
LatinSquare.growthRateZn.R1.H2. The logarithmic normalization is adapted
from @marcusbuffett's LatinSquare.growthRateZn.R1 reduction.
-/

namespace OMA.R_LatinSquare_numTransversalsZn_R1_H1_R1
open LatinSquare Real Filter Asymptotics
open scoped Topology

/-- The odd-order asymptotic for complete mappings of the cyclic group. -/
def H1 : Prop :=
  (fun n : ℕ ↦ (Nat.card {σ : Equiv.Perm (ZMod n) //
    Function.Bijective fun x ↦ x + σ x} : ℝ)) ~[atTop ⊓ principal {n : ℕ | Odd n}]
      fun n ↦ Real.exp (-(1 / 2)) * (n.factorial : ℝ)^2 / (n : ℝ)^(n-1)

/-- The two finite counts agree in every positive order. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → LatinSquare.z n =
  Nat.card {σ : Equiv.Perm (ZMod n) // Function.Bijective fun x ↦ x + σ x}

lemma cyclic_count_limit (asym : H1) (bridge : H2) :
    Tendsto (fun k : ℕ ↦ let n := 2*k+1; (LatinSquare.z n : ℝ) /
      ((n.factorial : ℝ)^2 / (n : ℝ)^(n-1))) atTop (𝓝 (Real.exp (-(1/2)))) := by
  let N (k : ℕ) := 2*k+1
  let c := Real.exp (-(1/2))
  have pos (k : ℕ) : 0 < N k := by dsimp [N]; omega
  have along : Tendsto N atTop (atTop ⊓ principal {n : ℕ | Odd n}) := by
    refine tendsto_inf.2 ⟨tendsto_atTop.2 (fun b ↦ ?_), tendsto_principal.2 ?_⟩
    · filter_upwards [eventually_ge_atTop b] with k hk
      dsimp [N]
      omega
    · exact Eventually.of_forall (fun k ↦ ⟨k, rfl⟩)
  unfold H1 at asym
  obtain ⟨u, lim, eqn⟩ := (asym.comp_tendsto along).exists_eq_mul
  have scaled : Tendsto (fun k ↦ u k * c) atTop (𝓝 c) := by
    simpa using lim.mul_const c
  apply scaled.congr'
  filter_upwards [eqn] with k hk
  change (Nat.card {σ : Equiv.Perm (ZMod (N k)) //
      Function.Bijective fun x ↦ x + σ x} : ℝ) =
    u k * (c * ((N k).factorial : ℝ)^2 / (N k : ℝ)^(N k-1)) at hk
  change u k * c = (LatinSquare.z (N k) : ℝ) /
    (((N k).factorial : ℝ)^2 / (N k : ℝ)^(N k-1))
  rw [bridge (N k) (pos k), hk]
  have hn : (0 : ℝ) < N k := by exact_mod_cast pos k
  have hf : (0 : ℝ) < (N k).factorial := by positivity
  field_simp [hn.ne', hf.ne']

lemma factorial_log_rate : Tendsto (fun n : ℕ ↦ (log (n.factorial : ℝ) -
  ((n : ℝ)-1)*log n) / n) atTop (𝓝 (-1)) := by
  have hst : Tendsto Stirling.stirlingSeq atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlogst : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / (n : ℝ)) atTop (𝓝 0) :=
    (hst.log (Real.sqrt_pos.mpr Real.pi_pos).ne').div_atTop tendsto_natCast_atTop_atTop
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun n : ℕ => (Real.log 2 / 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcomb : Tendsto (fun n : ℕ =>
      -1 + Real.log (Stirling.stirlingSeq n) / (n : ℝ) +
        (Real.log 2 / 2) / (n : ℝ) + (3 / 2 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
      atTop (𝓝 (-1)) := by
    simpa using (((tendsto_const_nhds (x := (-1 : ℝ))).add hlogst).add hconst).add
      (hlogn.const_mul (3 / 2 : ℝ))
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hst_pos : 0 < Stirling.stirlingSeq n := by
    rw [Stirling.stirlingSeq]
    positivity
  have hfac_eq : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Stirling.stirlingSeq]
    have hden : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    field_simp [hden]
  have hlog_fac : Real.log (n.factorial : ℝ) =
      Real.log (Stirling.stirlingSeq n) + (Real.log 2 + Real.log (n : ℝ)) / 2 +
        (n : ℝ) * (Real.log (n : ℝ) - 1) := by
    rw [hfac_eq, Real.log_mul hst_pos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hn_pos.ne',
      Real.log_pow, Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [hlog_fac]
  field_simp [hn_pos.ne']
  ring
end OMA.R_LatinSquare_numTransversalsZn_R1_H1_R1
end
-- STEP LatinSquare.numTransversalsZn.R1.H1.R1.H2
example : OMA.R_LatinSquare_numTransversalsZn_R1_H1_R1.H2 := by
  unfold OMA.R_LatinSquare_numTransversalsZn_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.numTransversalsZn.R1.H1.R1.H2
-- END LatinSquare.numTransversalsZn.R1.H1.R1

-- BEGIN LatinSquare.numTransversalsZn.R2
section

-- Credit: @jacklarmer.
namespace OMA.R_LatinSquare_numTransversalsZn_R2

/-- An exponential lower bound for complete mappings with a prescribed value at zero. -/
def H1 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 3 ≤ n → Odd n →
    a ^ n * (n-1).factorial ≤
      (Nat.card {σ : Equiv.Perm (ZMod n) //
        Function.Bijective (fun x ↦ x + σ x) ∧ σ 0 = 0} : ℝ)

/-- The finite upper bound obtained by pairing factors of the entropy product. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (LatinSquare.z (2*k+1) : ℝ) ≤
    (3/4 : ℝ)^k * (2*k+1).factorial

lemma cyclic_transversals_eq_complete_mappings (n : ℕ) (hn : 0 < n) :
    LatinSquare.z n = Nat.card {σ : Equiv.Perm (ZMod n) //
      Function.Bijective fun x ↦ x + σ x} := by
  classical
  cases n with
  | zero => omega
  | succ k =>
    let X := Fin (k + 1)
    let T := {f : X → X // Function.Injective f ∧ Function.Injective (fun x ↦ x + f x)}
    let C := {σ : Equiv.Perm X // Function.Bijective fun x ↦ x + σ x}
    have bij (f : X → X) (hf : Function.Injective f) : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩
    let e : T ≃ C :=
      { toFun := fun ⟨f, hf, hs⟩ ↦ ⟨Equiv.ofBijective f (bij f hf), bij _ hs⟩
        invFun := fun ⟨σ, hs⟩ ↦ ⟨σ, σ.injective, hs.injective⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨σ, _⟩ ↦ by
          apply Subtype.ext
          apply Equiv.ext
          intro x
          rfl }
    unfold LatinSquare.z numTransversals
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr e

lemma complete_mappings_factor (n : ℕ) (_hn : 0 < n) :
    Nat.card {σ : Equiv.Perm (ZMod n) // Function.Bijective fun x ↦ x + σ x} =
      n * Nat.card {σ : Equiv.Perm (ZMod n) //
        Function.Bijective (fun x ↦ x + σ x) ∧ σ 0 = 0} := by
  let G := ZMod n
  let C := {σ : Equiv.Perm G // Function.Bijective fun x ↦ x + σ x}
  let D := {σ : Equiv.Perm G // Function.Bijective (fun x ↦ x + σ x) ∧ σ 0 = 0}
  let t (a : G) : Equiv.Perm G :=
    { toFun := fun x ↦ x + a
      invFun := fun x ↦ x - a
      left_inv := fun x ↦ add_sub_cancel_right x a
      right_inv := fun x ↦ sub_add_cancel x a }
  let shift (p : C) (a : G) : C :=
    ⟨p.1.trans (t a), by
      have h := (t a).bijective.comp p.2
      simpa only [Function.comp_def, Equiv.trans_apply, t, Equiv.coe_fn_mk, add_assoc] using h⟩
  let e : C ≃ G × D :=
    { toFun := fun p ↦ (p.1 0, ⟨(shift p (-(p.1 0))).1,
        (shift p (-(p.1 0))).2, by simp [shift, t]⟩)
      invFun := fun q ↦ shift ⟨q.2.1, q.2.2.1⟩ q.1
      left_inv := by
        intro p
        apply Subtype.ext
        apply Equiv.ext
        intro x
        simp [shift, t]
      right_inv := by
        rintro ⟨a, σ, hs, hz⟩
        apply Prod.ext
        · simp [shift, t, hz]
        · apply Subtype.ext
          apply Equiv.ext
          intro x
          simp [shift, t, hz, add_assoc] }
  simpa only [Nat.card_prod, Nat.card_zmod, G, C, D] using Nat.card_congr e
end OMA.R_LatinSquare_numTransversalsZn_R2
end
-- STEP LatinSquare.numTransversalsZn.R2.H2
example : OMA.R_LatinSquare_numTransversalsZn_R2.H2 := by
  unfold OMA.R_LatinSquare_numTransversalsZn_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.numTransversalsZn.R2.H2
-- END LatinSquare.numTransversalsZn.R2

-- BEGIN LatinSquare.oddOrderLatinSquareTransversal.R1
section

/-!
Reduction LatinSquare.oddOrderLatinSquareTransversal.R1 (Ryser's conjecture for odd order).

Split by the algebraic structure of the square.

H1 is the classical group case: a Latin square of odd order that is isotopic to the Cayley table
of a group, `L i j = γ (α i * β j)` for bijections `α β : Fin n ≃ G` and `γ : G ≃ Fin n`, has a
transversal. In a group of odd order squaring is a bijection (`x = (x * x) ^ ((|G| + 1) / 2)`),
so the cells `(i, β⁻¹ (α i))` carry the distinct symbols `γ (α i * α i)`. This is the easy half of
the Hall-Paige theory (Euler for cyclic groups, Hall and Paige 1955 for odd order); it covers all
group-based squares of odd order, not progress on the conjecture.

H2 is the open remainder: Latin squares of odd order that are not isotopic to any group table.
-/

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1

open LatinSquare

/-- Group-based squares of odd order have a transversal. -/
def H1 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (L : LatinSquare n),
    (∃ (G : Type) (_ : Group G) (α β : Fin n ≃ G) (γ : G ≃ Fin n),
      ∀ i j, L.mat i j = γ (α i * β j)) →
    ∃ σ, IsTransversal L σ

/-- The open remainder: squares of odd order not isotopic to a group table. -/
def H2 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin n ≃ G) (γ : G ≃ Fin n),
      ∀ i j, L.mat i j = γ (α i * β j)) →
    ∃ σ, IsTransversal L σ
end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1
end
-- STEP LatinSquare.oddOrderLatinSquareTransversal.R1.H1
example : OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1.H1 := by
  unfold OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.oddOrderLatinSquareTransversal.R1.H1
-- END LatinSquare.oddOrderLatinSquareTransversal.R1

-- BEGIN LatinSquare.oddOrderLeq9LatinSquareTransversal.R1
section

-- Credit: @marcusbuffett
namespace OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1
open LatinSquare

/-- The enumeration in orders seven and nine, after fixing the first row and column. -/
def H1 : Prop := ∀ (n : ℕ) [NeZero n], n ∈ ({7,9} : Finset ℕ) → ∀ L : LatinSquare n,
  (∀ i, L.mat 0 i = i) → (∀ i, L.mat i 0 = i) → ∃ σ, IsTransversal L σ

/-- Exhaustive base cases up to order five in the same normalization. -/
def H2 : Prop := ∀ (n : ℕ) [NeZero n], n ∈ ({1,3,5} : Finset ℕ) → ∀ L : LatinSquare n,
  (∀ i, L.mat 0 i = i) → (∀ i, L.mat i 0 = i) → ∃ σ, IsTransversal L σ

/-- Reindexing rows and columns normalizes any Latin square and transports transversals back. -/
def H3 : Prop := ∀ (n : ℕ) [NeZero n] (L : LatinSquare n), ∃ M : LatinSquare n,
  (∀ i, M.mat 0 i = i) ∧ (∀ i, M.mat i 0 = i) ∧
  ((∃ σ, IsTransversal M σ) → ∃ σ, IsTransversal L σ)
end OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1
end
-- STEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H2
example : OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1.H2 := by
  unfold OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H2
-- STEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H3
example : OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1.H3 := by
  unfold OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H3
-- END LatinSquare.oddOrderLeq9LatinSquareTransversal.R1

-- BEGIN LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1
section

/-! McKay, McLeod and Wanless, *The number of transversals in a Latin
square* (2006), Table 2. At order nine an arbitrary pair of rows
determines a derangement on nine columns. Relabelling columns and symbols
puts this derangement into one of eight cycle forms. Normalizing the first
column again preserves the marked row and transports transversals back.
The order-seven case has its own finite enumeration. -/
namespace OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1
open LatinSquare

/-- The order-seven transversal theorem. -/
def H1 : Prop := ∀ L : LatinSquare 7, ∃ σ, IsTransversal L σ

/-- At order nine, check reduced squares with one specified canonical row. -/
def H2 : Prop := ∀ (L : LatinSquare 9), (∀ j, L.mat 0 j=j) → (∀ i, L.mat i 0=i) →
  ∀ a : Fin 9, a≠0 → (∃ i : Fin 8, ∀ j, L.mat a j =
    (![![1, 2, 3, 4, 5, 6, 7, 8, 0],
    ![1, 2, 3, 4, 5, 6, 0, 8, 7],
    ![1, 2, 3, 4, 5, 0, 7, 8, 6],
    ![1, 2, 3, 4, 0, 6, 7, 8, 5],
    ![1, 2, 3, 4, 0, 6, 5, 8, 7],
    ![1, 2, 3, 0, 5, 6, 4, 8, 7],
    ![1, 2, 0, 4, 5, 3, 7, 8, 6],
    ![1, 2, 0, 4, 3, 6, 5, 8, 7]] : Fin 8 → Fin 9 → Fin 9) i j) → ∃ σ, IsTransversal L σ

theorem fourSlots (m : Multiset ℕ) (total : m.sum = 9) (large : ∀ x∈m, 2≤x)
    (kinds : Fin 8 → Multiset ℕ)
    (check : ∀ a b c d : Fin 10, a.val≠1 → b.val≠1 → c.val≠1 → d.val≠1 →
      a.val+b.val+c.val+d.val=9 →
      ∃ i, (([a.val,b.val,c.val,d.val].filter (· != 0) : List ℕ) : Multiset ℕ) = kinds i) :
    ∃ i, m = kinds i := by
  have weight (q : Multiset ℕ) (h : ∀ x∈q, 2≤x) : 2*q.card≤q.sum := by
    induction q using Multiset.induction_on with
    | empty => simp
    | cons x xs ih =>
      have a := h x (by simp)
      have b := ih (fun y hy => h y (by simp [hy]))
      simp only [Multiset.card_cons,Multiset.sum_cons]
      omega
  have len : m.card≤4 := by have := weight m large; omega
  let q := m.toList ++ List.replicate (4-m.card) 0
  have len4 : q.length=4 := by simp [q]; omega
  have sum4 : q.sum=9 := by simpa [q] using total
  have non (x) (hx : x∈q) : x≠1 := by
    rcases List.mem_append.mp hx with h | h
    · have e := large x (by simpa using h)
      omega
    · have := (List.mem_replicate.mp h).2
      omega
  have keep : q.filter (· != 0) = m.toList := by
    have h : m.toList.filter (· != 0) = m.toList := by
      apply List.filter_eq_self.mpr
      intro x hx
      have e := large x (by simpa using hx)
      simpa using (by omega : x ≠ 0)
    simp [q,List.filter_append,h]
  have fields (xs : List ℕ) (hlen : xs.length=4) : ∃ a b c d, xs=[a,b,c,d] := by
    match xs with
    | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp_all
  obtain ⟨a,b,c,d,shape⟩ := fields q len4
  rw [shape] at sum4 non keep
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at sum4
  have h := check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩
    (non a (by simp)) (non b (by simp)) (non c (by simp)) (non d (by simp))
    (by change a+b+c+d=9; omega)
  obtain ⟨i,h⟩ := h
  exact ⟨i,by simpa only [keep,Multiset.coe_toList] using h⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem orderNine (nine : H2) (L : LatinSquare 9) (first : ∀ j, L.mat 0 j=j) :
    ∃ σ, IsTransversal L σ := by
  let rows : Fin 8 → Fin 9 → Fin 9 := ![![1, 2, 3, 4, 5, 6, 7, 8, 0],
    ![1, 2, 3, 4, 5, 6, 0, 8, 7],
    ![1, 2, 3, 4, 5, 0, 7, 8, 6],
    ![1, 2, 3, 4, 0, 6, 7, 8, 5],
    ![1, 2, 3, 4, 0, 6, 5, 8, 7],
    ![1, 2, 3, 0, 5, 6, 4, 8, 7],
    ![1, 2, 0, 4, 5, 3, 7, 8, 6],
    ![1, 2, 0, 4, 3, 6, 5, 8, 7]]
  let inv : Fin 8 → Fin 9 → Fin 9 := ![![8, 0, 1, 2, 3, 4, 5, 6, 7],
    ![6, 0, 1, 2, 3, 4, 5, 8, 7],
    ![5, 0, 1, 2, 3, 4, 8, 6, 7],
    ![4, 0, 1, 2, 3, 8, 5, 6, 7],
    ![4, 0, 1, 2, 3, 6, 5, 8, 7],
    ![3, 0, 1, 2, 6, 4, 5, 8, 7],
    ![2, 0, 1, 5, 3, 4, 8, 6, 7],
    ![2, 0, 1, 4, 3, 6, 5, 8, 7]]
  let kinds : Fin 8 → Multiset ℕ := ![({9} : Multiset ℕ), ({7, 2} : Multiset ℕ), ({6, 3} : Multiset ℕ), ({5, 4} : Multiset ℕ), ({5, 2, 2} : Multiset ℕ), ({4, 3, 2} : Multiset ℕ), ({3, 3, 3} : Multiset ℕ), ({3, 2, 2, 2} : Multiset ℕ)]
  let left : ∀ i j, inv i (rows i j)=j := by decide
  let right : ∀ i j, rows i (inv i j)=j := by decide
  let perms (i : Fin 8) : Equiv.Perm (Fin 9) := ⟨rows i, inv i, left i, right i⟩
  have ct : ∀ i, (perms i).cycleType = kinds i := by decide +kernel
  have partCheck : ∀ a b c d : Fin 10, a.val≠1 → b.val≠1 → c.val≠1 → d.val≠1 →
      a.val+b.val+c.val+d.val=9 →
      ∃ i, (([a.val,b.val,c.val,d.val].filter (· != 0) : List ℕ) : Multiset ℕ) = kinds i := by decide +kernel
  let f : Equiv.Perm (Fin 9) := Equiv.ofBijective (L.mat 1)
    ⟨L.row_injective 1,Finite.surjective_of_injective (L.row_injective 1)⟩
  have fixed (j : Fin 9) : f j ≠ j := by
    intro h
    have eq : L.mat 1 j = L.mat 0 j := h.trans (first j).symm
    exact (by decide : (1 : Fin 9) ≠ 0) (L.col_injective j eq)
  have supp : f.support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    exact Equiv.Perm.mem_support.mpr (fixed j)
  have total : f.cycleType.sum = 9 := by rw [f.sum_cycleType,supp]; simp
  obtain ⟨k,typeEq⟩ := fourSlots f.cycleType total (fun _ h =>
    Equiv.Perm.two_le_of_mem_cycleType h) kinds partCheck
  have conj : IsConj f (perms k) := Equiv.Perm.isConj_iff_cycleType_eq.mpr (typeEq.trans (ct k).symm)
  obtain ⟨e,he⟩ := isConj_iff.mp conj
  let old0 := e.symm 0
  let row : Fin 9 ≃ Fin 9 := Equiv.ofBijective (fun i => e (L.mat i old0))
    ⟨e.injective.comp (L.col_injective old0),
      Finite.surjective_of_injective (e.injective.comp (L.col_injective old0))⟩
  let M : LatinSquare 9 := {
    mat := fun i j => e (L.mat (row.symm i) (e.symm j))
    row_injective := fun i => e.injective.comp ((L.row_injective (row.symm i)).comp e.symm.injective)
    col_injective := fun j => e.injective.comp ((L.col_injective (e.symm j)).comp row.symm.injective) }
  have r0 : row 0=0 := by
    change e (L.mat 0 (e.symm 0))=0
    rw [first,e.apply_symm_apply]
  have top (j : Fin 9) : M.mat 0 j=j := by
    change e (L.mat (row.symm 0) (e.symm j))=j
    rw [show row.symm 0=0 from row.symm_apply_eq.mpr r0.symm,first,e.apply_symm_apply]
  have side (i : Fin 9) : M.mat i 0=i := row.apply_symm_apply i
  have nonzero : row 1 ≠ 0 := fun h => (by decide : (1 : Fin 9) ≠ 0)
    (row.injective (h.trans r0.symm))
  have marked (j : Fin 9) : M.mat (row 1) j = rows k j := by
    change e (L.mat (row.symm (row 1)) (e.symm j)) = rows k j
    rw [row.symm_apply_apply]
    exact DFunLike.congr_fun he j
  obtain ⟨g,cols,syms⟩ := nine M top side (row 1) nonzero ⟨k,marked⟩
  refine ⟨fun i => e.symm (g (row i)),e.symm.injective.comp (cols.comp row.injective),?_⟩
  intro i j eq
  have h : M.mat (row i) (g (row i)) = M.mat (row j) (g (row j)) := by
    change e (L.mat (row.symm (row i)) _) = e (L.mat (row.symm (row j)) _)
    rw [row.symm_apply_apply,row.symm_apply_apply]
    exact congrArg e eq
  exact row.injective (syms h)
end OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1
end
-- STEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1.H1
example : OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1.H1 := by
  unfold OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1.H1
-- END LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1

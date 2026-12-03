import Mathlib
import FormalConjectures.ErdosProblems.«962»
import FormalConjectures.ErdosProblems.«967»
import FormalConjectures.ErdosProblems.«968»
import FormalConjectures.ErdosProblems.«969»
import FormalConjectures.ErdosProblems.«971»
import FormalConjectures.ErdosProblems.«976»
import FormalConjectures.ErdosProblems.«977»
import FormalConjectures.ErdosProblems.«978»
import FormalConjectures.ErdosProblems.«97»
import Mathlib.NumberTheory.Primorial
set_option maxHeartbeats 40000

-- BEGIN Erdos962.erdos_962.R1
section

-- Reduction Erdos962.erdos_962.R1 of Erdős Problem 962
-- Credit: @Oceanswave

/-!
# Explicit `o(1)` Error-Function & `Nat.findGreatest` Elimination for Erdős Problem 962

Reduces Erdős Problem 962 (`∃ ε → 0, ∀ᶠ n, log (k n) ≤ (log n)^(1/2 + ε n)`) into two exact,
lossless components:
1. `H1`: **Step-Function `o(1)` Construction & `findGreatest` Bridge** — constructs an explicit
   vanishing sequence `ε : ℕ → ℝ` via a monotone threshold schedule from the discrete `1 / d`
   upper bounds on `Erdos962Prop n r` and unpacks `Erdos962.k n = Nat.findGreatest ...`.
2. `H2`: **Discrete Exponent `1/2 + 1/d` Upper-Bound Core** — for every `d ≥ 1`, eventually in `n`,
   every `r` satisfying `Erdos962Prop n r` obeys `log r ≤ (log n)^(1/2 + 1/d)`.
-/

namespace OMA.R_Erdos962_erdos_962_R1

open Filter Real
open scoped Classical

/-- Step-function `o(1)` construction and `Nat.findGreatest` bridge: uniform eventual bounds
`log r ≤ (log n)^(1/2 + 1/d)` for all `r` satisfying `Erdos962Prop n r` imply `Erdos962.erdos_962`. -/
def H1 : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ))) →
  ∃ ε : ℕ → ℝ,
    (∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, |ε n| < δ) ∧
    ∀ᶠ n : ℕ in atTop,
      Real.log (Erdos962.k n : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + ε n)

/-- Discrete exponent `1/2 + 1/d` upper-bound core: for every `d ≥ 1`, for all sufficiently large
`n`, any `r` with `m + 1, …, m + r` (`m ≤ n`) each having a prime factor `> r` satisfies
`log r ≤ (log n)^(1/2 + 1/d)`. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ))
end OMA.R_Erdos962_erdos_962_R1
end
-- STEP Erdos962.erdos_962.R1.H1
example : OMA.R_Erdos962_erdos_962_R1.H1 := by
  unfold OMA.R_Erdos962_erdos_962_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos962.erdos_962.R1.H1
-- END Erdos962.erdos_962.R1

-- BEGIN Erdos967.erdos_967.variants.tauberian.R1
section
/-! Wiener smoothing and the logarithmic character obstruction for the Erdős–Ingham criterion. -/
namespace OMA.R_Erdos967_erdos_967_variants_tauberian_R1
open Filter Set Real MeasureTheory Erdos967
open scoped Topology

/-- The Wiener implication for compact interval averages on the multiplicative scale. -/
def H1 : Prop := ∀ (a : ℕ → ℕ), StrictMono a → 1 < a 0 → Summable (fun k => 1 / (a k : ℝ)) →
  (∀ t : ℝ, 1 + (∑' k, summand t (a k)) ≠ 0) →
  ∀ f : ℝ → ℝ, Monotone f → (∀ x, 0 ≤ f x) → (∀ x < 1, f x = 0) →
    (∀ x y : ℝ, BddAbove (f '' Icc x y)) →
    Tendsto (fun x : ℝ => (f x + ∑' k, f (x / (a k : ℝ))) / x) atTop
      (𝓝 (1 + ∑' k, 1 / (a k : ℝ))) →
    ∀ u v : ℝ, 0 < u → u < v →
      Tendsto (fun x : ℝ => ∫ y in u..v, f (x*y)/x) atTop (𝓝 ((v^2-u^2)/2))

/-- A spectral zero cancels the logarithmic cosine in the convolution.
The cutoff at one only affects a summable reciprocal tail. -/
def H2 : Prop := ∀ (a : ℕ → ℕ), StrictMono a → 1 < a 0 → Summable (fun k => 1 / (a k : ℝ)) →
  ∀ (t c : ℝ), 1 + (∑' k, summand t (a k)) = 0 →
    let f := fun x : ℝ => if 1 ≤ x then x*(1+c*cos (t*log x)) else 0
    Tendsto (fun x : ℝ => (f x + ∑' k, f (x / (a k : ℝ))) / x) atTop
      (𝓝 (1 + ∑' k, 1 / (a k : ℝ)))

lemma unsmooth {f : ℝ → ℝ} (hm : Monotone f)
    (hav : ∀ u v : ℝ, 0 < u → u < v →
      Tendsto (fun x : ℝ => ∫ y in u..v, f (x*y)/x) atTop (𝓝 ((v^2-u^2)/2))) :
    Tendsto (fun x : ℝ => f x / x) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hde : δ ≤ ε/2 := min_le_left _ _
  have hdu : δ ≤ 1/2 := min_le_right _ _
  have hright := (hav 1 (1+δ) zero_lt_one (by linarith)).eventually_lt_const
      (show ((1+δ)^2-1^2)/2 < δ*(1+ε) by nlinarith [mul_pos hd (show 0 < ε-δ/2 by linarith)])
  have hleft := (hav (1-δ) 1 (by linarith) (by linarith)).eventually_const_lt
      (show δ*(1-ε) < (1^2-(1-δ)^2)/2 by nlinarith [mul_pos hd (show 0 < ε-δ/2 by linarith)])
  filter_upwards [hright,hleft,eventually_gt_atTop (0:ℝ)] with x hr hl hx
  have hmon : Monotone (fun y : ℝ => f (x*y)/x) := fun y z hyz =>
    div_le_div_of_nonneg_right (hm (mul_le_mul_of_nonneg_left hyz hx.le)) hx.le
  have left := intervalIntegral.integral_mono_on (show 1-δ ≤ 1 by linarith)
    (hmon.intervalIntegrable (μ := volume)) (intervalIntegrable_const (c := f x/x))
    (fun y hy => div_le_div_of_nonneg_right (hm (by nlinarith [mul_le_mul_of_nonneg_left hy.2 hx.le])) hx.le)
  have right := intervalIntegral.integral_mono_on (show 1 ≤ 1+δ by linarith)
    (intervalIntegrable_const (c := f x/x)) (hmon.intervalIntegrable (μ := volume))
    (fun y hy => div_le_div_of_nonneg_right (hm (by nlinarith [mul_le_mul_of_nonneg_left hy.1 hx.le])) hx.le)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at left right
  have hi : δ*(f x/x) < δ*(1+ε) := by linarith only [right.trans_lt hr]
  have lo : δ*(1-ε) < δ*(f x/x) := by linarith only [hl.trans_le left]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [lt_of_mul_lt_mul_left lo hd.le, lt_of_mul_lt_mul_left hi hd.le]

lemma witness (t : ℝ) :
    ∃ c : ℝ, let f := fun x : ℝ => if 1 ≤ x then x*(1+c*cos (t*log x)) else 0
    Monotone f ∧ (∀ x, 0 ≤ f x) ∧ ¬ Tendsto (fun x => f x / x) atTop (𝓝 1) := by
  let c := (1 + |t|)⁻¹
  let g := fun x : ℝ => x*(1+c*cos (t*log x))
  have hc : 0 < c := by dsimp [c]; positivity
  have hct : c*(1+|t|) = 1 := by dsimp [c]; field_simp
  have hc1 : c ≤ 1 := by nlinarith [mul_nonneg hc.le (abs_nonneg t)]
  have nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := mul_nonneg hx (by
    nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (t*log x)) hc.le])
  have der (x : ℝ) (hx : 0 < x) : HasDerivAt g (1+c*cos (t*log x)-c*t*sin (t*log x)) x := by
    have hd := ((hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).add
      ((((Real.hasDerivAt_log hx.ne').const_mul t).cos).const_mul c)))
    convert hd using 1 <;> try rfl
    all_goals
      simp [Function.const_def, id]
      field_simp [hx.ne']
      ring
  have gm : MonotoneOn g (Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (fun x hx => (der x (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt)
      (fun x hx => (der x (zero_lt_one.trans_le (interior_subset hx))).hasDerivWithinAt)
    intro x _
    have hbound : t*sin (t*log x) ≤ |t| := calc
      _ ≤ |t * sin (t*log x)| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (t*log x)) (abs_nonneg t)).trans_eq (mul_one _)
    nlinarith [mul_le_mul_of_nonneg_left hbound hc.le,
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (t*log x)) hc.le]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : 1 ≤ x
    · simpa [hx,hx.trans hxy] using gm hx (hx.trans hxy) hxy
    · by_cases hy : 1 ≤ y
      · simpa [hx,hy] using nonneg (zero_le_one.trans hy)
      · simp [hx,hy]
  · intro x
    dsimp only
    split_ifs with h
    · exact nonneg (zero_le_one.trans h)
    · exact le_rfl
  · intro hlim
    let d := if t = 0 then 1 else 2*π/|t|
    have hd : 0 < d := by dsimp [d]; split_ifs with h <;> positivity
    let X := fun n : ℕ => exp ((n : ℝ)*d)
    have htop : Tendsto X atTop atTop := Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
    have hcos (n : ℕ) : cos (t*log (X n)) = 1 := by
      rw [show log (X n) = n*d from Real.log_exp _]
      rcases lt_trichotomy t 0 with ht | ht | ht
      · have he : t*(n*d) = -(n*(2*π)) := by dsimp [d]; rw [if_neg ht.ne, abs_of_neg ht]; field_simp [ht.ne]
        rw [he,cos_neg,cos_nat_mul_two_pi]
      · simp [ht]
      · have he : t*(n*d) = n*(2*π) := by dsimp [d]; rw [if_neg ht.ne', abs_of_pos ht]; field_simp
        rw [he,cos_nat_mul_two_pi]
    have hcst : Tendsto (fun _ : ℕ => 1+c) atTop (𝓝 1) := (hlim.comp htop).congr fun n => by
      have hX : 1 ≤ X n := Real.one_le_exp (by positivity)
      simp [hX,hcos, (zero_lt_one.trans_le hX).ne']
    have he := tendsto_nhds_unique hcst (tendsto_const_nhds (x := 1+c))
    linarith
end OMA.R_Erdos967_erdos_967_variants_tauberian_R1
end
-- STEP Erdos967.erdos_967.variants.tauberian.R1.H1
example : OMA.R_Erdos967_erdos_967_variants_tauberian_R1.H1 := by
  unfold OMA.R_Erdos967_erdos_967_variants_tauberian_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos967.erdos_967.variants.tauberian.R1.H1
-- STEP Erdos967.erdos_967.variants.tauberian.R1.H2
example : OMA.R_Erdos967_erdos_967_variants_tauberian_R1.H2 := by
  unfold OMA.R_Erdos967_erdos_967_variants_tauberian_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos967.erdos_967.variants.tauberian.R1.H2
-- END Erdos967.erdos_967.variants.tauberian.R1

-- BEGIN Erdos968.erdos_968.variants.infinite_decreasingTriples.R1
section

/-! Maynard's small gaps theorem supplies arbitrarily late bounded intervals
containing at least three primes. Chebyshev's upper bound supplies the
zero density of the primes. Extracting consecutive primes from each
interval and comparing the two normalized gaps gives the required triples.
Reference: J. Maynard, Small gaps between primes, Ann. of Math. 181 (2015). -/

namespace OMA.R_Erdos968_erdos_968_variants_infinite_decreasingTriples_R1
open Filter Erdos968

def H1 : Prop := ∃ B : ℕ, ∀ X : ℕ, ∃ m ≥ X,
  3 ≤ ((Finset.Icc m (m + B)).filter Nat.Prime).card

def H2 : Prop := ∀ δ : ℝ, 0 < δ →
  ∀ᶠ x : ℕ in atTop, (x.primeCounting : ℝ) < δ * x

-- Converting the ordered elements of the interval to their global
-- prime indices allows the intermediate primes to be taken consecutive.
lemma get_cluster (B X : ℕ) (h : ∀ T : ℕ, ∃ m ≥ T,
    3 ≤ ((Finset.Icc m (m + B)).filter Nat.Prime).card) :
    ∃ i > X, Nat.nth Nat.Prime (i+2) ≤ Nat.nth Nat.Prime i + B := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  obtain ⟨m, hX, hm⟩ := h (Nat.nth Nat.Prime X + 1)
  let s := (Finset.Icc m (m+B)).filter Nat.Prime
  change 3 ≤ s.card at hm
  let f := s.orderEmbOfFin (k := s.card) rfl
  let a : Fin s.card := ⟨0, by omega⟩
  let b : Fin s.card := ⟨1, by omega⟩
  let c : Fin s.card := ⟨2, by omega⟩
  have item (j : Fin s.card) : (m ≤ f j ∧ f j ≤ m+B) ∧ Nat.Prime (f j) := by
    have mem : f j ∈ s := s.orderEmbOfFin_mem rfl j
    exact ⟨Finset.mem_Icc.mp (Finset.mem_filter.mp mem).1, (Finset.mem_filter.mp mem).2⟩
  obtain ⟨i, _, hi⟩ := Nat.exists_lt_card_nth_eq (item a).2
  obtain ⟨j, _, hj⟩ := Nat.exists_lt_card_nth_eq (item b).2
  obtain ⟨k, _, hk⟩ := Nat.exists_lt_card_nth_eq (item c).2
  have ij : i < j := mono.lt_iff_lt.mp (hi.trans_lt ((f.strictMono (show a < b by change (0:ℕ) < 1; decide)).trans_eq hj.symm))
  have jk : j < k := mono.lt_iff_lt.mp (hj.trans_lt ((f.strictMono (show b < c by change (1:ℕ) < 2; decide)).trans_eq hk.symm))
  have xi : X < i := mono.lt_iff_lt.mp (by rw [hi]; exact lt_of_lt_of_le (by omega : Nat.nth Nat.Prime X < m) (item a).1.1)
  refine ⟨i, xi, ?_⟩
  calc
    Nat.nth Nat.Prime (i+2) ≤ Nat.nth Nat.Prime k := mono.monotone (by omega)
    _ = f c := hk
    _ ≤ m + B := (item c).1.2
    _ ≤ Nat.nth Nat.Prime i + B := by rw [hi]; exact Nat.add_le_add_right (item a).1.1 B

lemma eventual_large (h : H2) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, (B:ℝ)*((n:ℝ)+1) < Nat.nth Nat.Prime n := by
  have pos : 0 < (B:ℝ)+1 := by positivity
  have t := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  filter_upwards [t.eventually (h (1/((B:ℝ)+1)) (by positivity))] with n hn
  have pc : (Nat.nth Nat.Prime n).primeCounting = n+1 := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime n + 1) = n+1
    rw [Nat.count_succ, if_pos (Nat.prime_nth_prime n)]
    exact congrArg (· + 1) (Nat.primeCounting'_nth_eq n)
  rw [pc] at hn
  push_cast at hn
  rw [one_div_mul_eq_div] at hn
  have hh := (lt_div_iff₀ pos).mp hn
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma ratio_step (i B : ℕ) (bound : Nat.nth Nat.Prime (i+1) ≤ Nat.nth Nat.Prime i+B)
    (large : (B:ℝ)*((i:ℝ)+1) < Nat.nth Nat.Prime i) : u (i+1) < u i := by
  unfold u
  push_cast
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have gap : (Nat.nth Nat.Prime (i+1):ℝ) ≤ Nat.nth Nat.Prime i + (B:ℝ) := by exact_mod_cast bound
  have scaled := mul_le_mul_of_nonneg_right gap (show 0 ≤ (i:ℝ)+1 by positivity)
  linarith only [scaled,large]
end OMA.R_Erdos968_erdos_968_variants_infinite_decreasingTriples_R1
end
-- STEP Erdos968.erdos_968.variants.infinite_decreasingTriples.R1.H2
example : OMA.R_Erdos968_erdos_968_variants_infinite_decreasingTriples_R1.H2 := by
  unfold OMA.R_Erdos968_erdos_968_variants_infinite_decreasingTriples_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos968.erdos_968.variants.infinite_decreasingTriples.R1.H2
-- END Erdos968.erdos_968.variants.infinite_decreasingTriples.R1

-- BEGIN Erdos968.erdos_968.variants.infinite_increasingTriples.R1
section

/-! Increasing triples of u_n = p_n / n from chains of large gaps. Ford, Maynard and Tao,
Chains of large gaps between primes (2018), Theorem 1 with k = 2: there are consecutive
gaps p_(n+1) - p_n and p_(n+2) - p_(n+1) below X that both exceed a constant times
log X log log X log log log log X / log log log X, hence any fixed multiple of log X,
for all large X. The Chebyshev lower bound for the prime counting function gives
u_n at most 2 log p_n, so both gaps beat the local thresholds u_n and u_(n+1), which is
exactly u_n < u_(n+1) < u_(n+2). -/

namespace OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1
open Filter

/-- Two consecutive prime gaps exceeding any fixed multiple of the logarithm,
a consequence of the Ford-Maynard-Tao theorem on chains of large gaps. -/
def H1 : Prop := ∀ C : ℝ, ∀ N : ℕ, ∃ n ≥ N,
  C * Real.log (Nat.nth Nat.Prime n) ≤
      (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) ∧
  C * Real.log (Nat.nth Nat.Prime (n + 1)) ≤
      (Nat.nth Nat.Prime (n + 2) : ℝ) - (Nat.nth Nat.Prime (n + 1) : ℝ)

/-- The Chebyshev bound for the normalized n-th prime. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  Erdos968.u n ≤ 2 * Real.log (Nat.nth Nat.Prime n)
end OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1
end
-- STEP Erdos968.erdos_968.variants.infinite_increasingTriples.R1.H2
example : OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1.H2 := by
  unfold OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos968.erdos_968.variants.infinite_increasingTriples.R1.H2
-- END Erdos968.erdos_968.variants.infinite_increasingTriples.R1

-- BEGIN Erdos968.erdos_968.variants.infinite_increasingTriples.R2
section

/-!
An isolated reduced residue class and Linnik's least-prime theorem give an
alternative to invoking a theorem on consecutive prime gaps. The square of the
modulus lets us place the central prime above twice the modulus while keeping
its logarithm under control.

Credit: @yuka30240
-/

namespace OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R2

private lemma normalized_le_log (n : ℕ) :
    Erdos968.u n ≤ 16 * Real.log (Nat.nth Nat.Prime n) := by
  let p := Nat.nth Nat.Prime n
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hcount : Nat.primeCounting p = n + 1 :=
    Nat.count_nth_succ (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
  have hc := Chebyshev.pi_ge p
  rw [div_le_iff₀ (Real.log_pos (by linarith : (1 : ℝ) < p)), hcount] at hc
  push_cast at hc
  have ht := Real.log_le_sub_one_of_pos (show 0 < ((p : ℝ) + 1) / 2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at ht
  have hlo : (0.69 : ℝ) * p ≤ p * Real.log 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)
  change (p : ℝ) / (n + 1) ≤ 16 * Real.log p
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hc, ht, hlo, Real.log_two_lt_d9, hp]

private lemma increasing_of_gap (n : ℕ)
    (h : Erdos968.u n < (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n) :
    Erdos968.u n < Erdos968.u (n + 1) := by
  unfold Erdos968.u at h ⊢
  push_cast
  rw [div_lt_iff₀ (by positivity)] at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- All other primes lie outside the covered offsets. Primes dividing q are
handled separately, since they need not be coprime to q. -/
private lemma radius_le_prime_dist {q a r p : ℕ} (hq : 0 < q) (hr : r ≤ q)
    (hcover : ∀ d, 0 < d → d ≤ r → ¬ (a + d).Coprime q ∧ ¬ (a + (q - d)).Coprime q)
    (hlift : 2 * q ≤ p) (hres : p ≡ a [MOD q])
    {s : ℕ} (hs : s.Prime) (hne : s ≠ p) : r ≤ Nat.dist s p := by
  by_cases hsmall : s ≤ q
  · rw [Nat.dist_eq_sub_of_le (by omega)]
    omega
  have hunit := hs.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq (by omega))
  by_contra! hclose
  rcases lt_or_gt_of_ne hne with hleft | hright
  · rw [Nat.dist_eq_sub_of_le hleft.le] at hclose
    let d := p - s
    have hd : 0 < d := Nat.sub_pos_of_lt hleft
    have hdr : d ≤ r := hclose.le
    have heq : p + (q - d) = s + q := by dsimp [d] at *; omega
    have hshift := hres.add_right (q - d)
    rw [heq] at hshift
    have hsmod : s ≡ a + (q - d) [MOD q] := by simpa [Nat.ModEq] using hshift
    exact (hcover d hd hdr).2 (hsmod.gcd_eq.symm.trans hunit)
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hright.le] at hclose
    let d := s - p
    have hshift := hres.add_right d
    have heq : p + d = s := by dsimp [d]; omega
    rw [heq] at hshift
    exact (hcover d (Nat.sub_pos_of_lt hright) hclose.le).1 (hshift.gcd_eq.symm.trans hunit)

/-- An isolated invertible class on the circle of residues modulo q.
This is the fixed-logarithmic-radius consequence of Maier and Rassias,
*The ternary Goldbach problem with a prime and two isolated primes*, Theorem 2.1.
The term a + (q - d) represents the offset to the left without truncated subtraction. -/
def H1 : Prop := ∀ K Q : ℕ, ∃ q ≥ Q, ∃ a r : ℕ,
    a < q ∧ a.Coprime q ∧ r ≤ q ∧ (K : ℝ) * Real.log q ≤ r ∧
    ∀ d, 0 < d → d ≤ r → ¬ (a + d).Coprime q ∧ ¬ (a + (q - d)).Coprime q

/-- Linnik's bound for the least prime in a reduced residue class.
For q ≥ 2 the absolute multiplicative constant can be absorbed into the exponent. -/
def H2 : Prop := ∃ L : ℕ, ∀ q a : ℕ, 2 ≤ q → a.Coprime q →
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ p ≤ q ^ L
end OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R2
end
-- STEP Erdos968.erdos_968.variants.infinite_increasingTriples.R2.H1
example : OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R2.H1 := by
  unfold OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos968.erdos_968.variants.infinite_increasingTriples.R2.H1
-- END Erdos968.erdos_968.variants.infinite_increasingTriples.R2

-- BEGIN Erdos969.erdos_969.variants.evelyn_linfoot.R1
section

/-!
The Dirichlet series of the squarefree indicator is ζ(s)/ζ(2s).
An error of order o(x^(1/4)) would force the numerator to vanish at
each nonreal zero of the denominator on or to the right of Re s = 1/4.

For the integral transform behind this argument, see Mossinghoff,
Oliveira e Silva and Trudgian, The distribution of k-free numbers,
equations (4) and (5), https://arxiv.org/abs/1912.04972.
-/

namespace OMA.R_Erdos969_erdos_969_variants_evelyn_linfoot_R1

open Filter Asymptotics

/-- Half of a nontrivial zeta zero of least positive height gives such a point.
The functional equation allows the zero to be chosen with real part at least one half. -/
def H1 : Prop :=
  ∃ z : ℂ, (1 / 4 : ℝ) ≤ z.re ∧ z.im ≠ 0 ∧
    riemannZeta (2 * z) = 0 ∧ riemannZeta z ≠ 0

/-- Every positive integer is uniquely a square times a squarefree integer.
Multiplication of the two absolutely convergent series gives this identity. -/
def H2 : Prop :=
  ∀ s : ℂ, 1 < s.re →
    LSeries (fun n : ℕ => (Erdos969.squarefreeCounting n : ℂ) -
      (Erdos969.squarefreeCounting (n - 1) : ℂ)) s * riemannZeta (2 * s) = riemannZeta s

/-- Abelian boundary estimate for first differences of a counting function.
Partial summation continues the error transform to Re s > 1/4. At the boundary,
its product with a positive real increment tends to zero as the increment tends
to zero. This last limit includes the endpoint even when the zeta zero is multiple. -/
def H3 : Prop :=
  ∀ (A : ℕ → ℕ) (c : ℝ) (z : ℂ), (1 / 4 : ℝ) ≤ z.re → z.im ≠ 0 →
    riemannZeta (2 * z) = 0 →
    (∀ s : ℂ, 1 < s.re →
      LSeries (fun n : ℕ => (A n : ℂ) - (A (n - 1) : ℂ)) s *
        riemannZeta (2 * s) = riemannZeta s) →
    ((fun n : ℕ => |(A n : ℝ) - c * n|) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ))) →
    riemannZeta z = 0
end OMA.R_Erdos969_erdos_969_variants_evelyn_linfoot_R1
end
-- STEP Erdos969.erdos_969.variants.evelyn_linfoot.R1.H1
example : OMA.R_Erdos969_erdos_969_variants_evelyn_linfoot_R1.H1 := by
  unfold OMA.R_Erdos969_erdos_969_variants_evelyn_linfoot_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos969.erdos_969.variants.evelyn_linfoot.R1.H1
-- STEP Erdos969.erdos_969.variants.evelyn_linfoot.R1.H2
example : OMA.R_Erdos969_erdos_969_variants_evelyn_linfoot_R1.H2 := by
  unfold OMA.R_Erdos969_erdos_969_variants_evelyn_linfoot_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos969.erdos_969.variants.evelyn_linfoot.R1.H2
-- STEP Erdos969.erdos_969.variants.evelyn_linfoot.R1.H3
example : OMA.R_Erdos969_erdos_969_variants_evelyn_linfoot_R1.H3 := by
  unfold OMA.R_Erdos969_erdos_969_variants_evelyn_linfoot_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos969.erdos_969.variants.evelyn_linfoot.R1.H3
-- END Erdos969.erdos_969.variants.evelyn_linfoot.R1

-- BEGIN Erdos97.erdos_97.variants.three_unit_distance_cut_min.R1
section

/-! Construction and exclusion for the Fishburn–Reeds cut minimum. -/

open Erdos97 EuclideanGeometry
open scoped Classical EuclideanGeometry

namespace OMA.R_Erdos97_erdos_97_variants_three_unit_distance_cut_min_R1

/-- Construct a twenty-vertex convex set with a cut having three unit neighbors
on the opposite side at every vertex. -/
def H1 : Prop :=
  ∃ V A B : Finset ℝ², 20 = V.card ∧ ConvexIndep V ∧ A.Nonempty ∧ B.Nonempty ∧
    IsCut V A B ∧ HasNUnitDistancePointsOn 3 B A ∧ HasNUnitDistancePointsOn 3 A B

/-- Exclude all such configurations with fewer than twenty vertices. -/
def H2 : Prop :=
  ∀ V A B : Finset ℝ², ConvexIndep V → A.Nonempty → B.Nonempty →
    IsCut V A B → HasNUnitDistancePointsOn 3 B A → HasNUnitDistancePointsOn 3 A B →
    20 ≤ V.card
end OMA.R_Erdos97_erdos_97_variants_three_unit_distance_cut_min_R1
end
-- STEP Erdos97.erdos_97.variants.three_unit_distance_cut_min.R1.H1
example : OMA.R_Erdos97_erdos_97_variants_three_unit_distance_cut_min_R1.H1 := by
  unfold OMA.R_Erdos97_erdos_97_variants_three_unit_distance_cut_min_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos97.erdos_97.variants.three_unit_distance_cut_min.R1.H1
-- STEP Erdos97.erdos_97.variants.three_unit_distance_cut_min.R1.H2
example : OMA.R_Erdos97_erdos_97_variants_three_unit_distance_cut_min_R1.H2 := by
  unfold OMA.R_Erdos97_erdos_97_variants_three_unit_distance_cut_min_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos97.erdos_97.variants.three_unit_distance_cut_min.R1.H2
-- END Erdos97.erdos_97.variants.three_unit_distance_cut_min.R1

-- BEGIN Erdos971.erdos_971.R1
section

-- Reduction Erdos971.erdos_971.R1 of Erdős Problem 971
-- Credit: @Oceanswave

/-!
# Dirichlet-Theorem `sInf`-Elimination & Rational-Constant Reduction of Erdős Problem 971

Reduces Erdős Problem 971 (existence of `c, C > 0` such that eventually at least `C * φ(d)`
coprime residues `a < d` have `leastCongruentPrime a d > (1 + c) * φ(d) * log d`) into two exact,
lossless components:
1. `H1`: **Dirichlet Existence & `sInf`-Elimination Bridge** — applies Dirichlet's theorem on
   primes in arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq`) to prove that for
   every `a.Coprime d` (`d ≥ 1`), `leastCongruentPrime a d` is an actual prime congruent to
   `a (mod d)`, hence `leastCongruentPrime a d > T` follows directly from
   `∀ p, p.Prime → p ≡ a [MOD d] → p > T`.
2. `H2`: **Direct Prime-Exclusion Core** — eliminates `sInf` (`leastCongruentPrime`) and real
   existential parameters into positive integers `m, M ≥ 1` such that eventually at least
   `φ(d) / M` coprime residues `a < d` have no prime `p ≡ a [MOD d]` up to
   `(1 + 1 / m) * φ(d) * log d`.
-/

namespace OMA.R_Erdos971_erdos_971_R1

open Filter Finset Real
open scoped Classical

/-- Dirichlet existence and `sInf`-elimination bridge: using Dirichlet's theorem on primes in
arithmetic progressions to replace `leastCongruentPrime a d > T` by universal prime exclusion
`∀ p, p.Prime → p ≡ a [MOD d] → p > T` implies `Erdos971.erdos_971`. -/
def H1 : Prop :=
  (∃ m M : ℕ, 1 ≤ m ∧ 1 ≤ M ∧ ∀ᶠ d : ℕ in atTop,
    d.totient ≤ M * ((Finset.range d).filter (fun a =>
      a.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD d] →
        (1 + (1 : ℝ) / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ) < (p : ℝ))).card) →
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
    C * (d.totient : ℝ) ≤
      (((Finset.range d).filter (fun a =>
        a.Coprime d ∧ (Erdos971.leastCongruentPrime a d : ℝ) >
          (1 + c) * (d.totient : ℝ) * Real.log (d : ℝ))).card : ℝ)

/-- Direct prime-exclusion core: there exist positive integers `m, M ≥ 1` such that for all
sufficiently large `d`, at least `φ(d) / M` coprime residues `a < d` admit no prime `p ≡ a [MOD d]`
with `p ≤ (1 + 1 / m) * φ(d) * log d`. -/
def H2 : Prop :=
  ∃ m M : ℕ, 1 ≤ m ∧ 1 ≤ M ∧ ∀ᶠ d : ℕ in atTop,
    d.totient ≤ M * ((Finset.range d).filter (fun a =>
      a.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD d] →
        (1 + (1 : ℝ) / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ) < (p : ℝ))).card
end OMA.R_Erdos971_erdos_971_R1
end
-- STEP Erdos971.erdos_971.R1.H1
example : OMA.R_Erdos971_erdos_971_R1.H1 := by
  unfold OMA.R_Erdos971_erdos_971_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos971.erdos_971.R1.H1
-- END Erdos971.erdos_971.R1

-- BEGIN Erdos976.erdos_976.variants.erdos.R1
section

/-! Erdős's bound F(f, n) ≫ n (log n)^(c log log log n) for the greatest prime factor of
f(1) ... f(n) from Tenenbaum's stronger bound F(f, n) ≫ n exp ((log n)^c), which is the
catalogue's Erdos976.erdos_976.variants.tenenbaum. With y = log log n one has
(log n)^(log log log n) = exp (y log y) and exp ((log n)^c) = exp (exp (c y)), and
y log y ≤ exp (c y) for large y; that comparison is a statement about real functions only. -/

namespace OMA.R_Erdos976_erdos_976_variants_erdos_R1
open Filter Asymptotics

/-- Tenenbaum's lower bound for the greatest prime factor of f(1) ... f(n). -/
def H1 : Prop := ∀ f : Polynomial ℤ, Irreducible f → 2 ≤ f.natDegree →
  ∃ c > (0 : ℝ), (fun n : ℕ ↦ (n : ℝ) * Real.exp (Real.log n ^ c)) =O[atTop]
    fun n ↦ (Erdos976.F f n : ℝ)

/-- n (log n)^(log log log n) is O(n exp ((log n)^c)) for every positive c. -/
def H2 : Prop := ∀ c > (0 : ℝ),
  (fun n : ℕ ↦ (n : ℝ) * Real.log n ^ Real.log (Real.log (Real.log n))) =O[atTop]
    (fun n : ℕ ↦ (n : ℝ) * Real.exp (Real.log n ^ c))
end OMA.R_Erdos976_erdos_976_variants_erdos_R1
end
-- STEP Erdos976.erdos_976.variants.erdos.R1.H2
example : OMA.R_Erdos976_erdos_976_variants_erdos_R1.H2 := by
  unfold OMA.R_Erdos976_erdos_976_variants_erdos_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos976.erdos_976.variants.erdos.R1.H2
-- END Erdos976.erdos_976.variants.erdos.R1

-- BEGIN Erdos977.erdos_977.variants.factorial.R1
section

-- Reduction Erdos977.erdos_977.variants.factorial.R1 of Erdős Problem 977 (factorial case)
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# P(n! + 1) / n tends to infinity, from an abc estimate

The conditional argument of Murty and Wong, *The ABC conjecture and prime divisors of the Lucas
and Lehmer sequences* (2002), who get `P(n! + 1) > (1 + o(1)) n log n` from the abc conjecture.
Here `P` is the greatest prime factor and `rad` the product of the prime factors.

* `H1` (open core): the abc inequality with exponent 3/2 for the triples `(1, n!, n! + 1)`,
  whose radical is `primorial n * rad (n! + 1)`. This is word for word `H3` of
  `Erdos936.erdos_936.variants.factorial_add_one.R1`.
* `H2` (elementary): factorials eventually dominate every fixed geometric sequence.

`main`: every prime factor of `c = n! + 1` is at most `P`, so `rad c ≤ primorial P ≤ 4 ^ P`,
and `primorial n ≤ 4 ^ n`. If `P ≤ A * n` then `H1` gives `c ^ 2 ≤ C * (64 ^ (1 + A)) ^ n`,
which `H2` contradicts for large `n`. So `P > A * n` eventually, for every `A`.
-/

open Finset Filter Nat

namespace OMA.R_Erdos977_erdos_977_variants_factorial_R1

/-- The abc estimate with exponent 3/2 for the triples `(1, n!, n! + 1)`, written with
integer powers. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ,
    let c := n.factorial + 1
    c ^ 2 ≤ C * (primorial n * (∏ p ∈ c.primeFactors, p)) ^ 3

/-- Factorials eventually dominate every fixed geometric sequence. -/
def H2 : Prop :=
  ∀ C K : ℕ, ∀ᶠ n : ℕ in atTop, C * K ^ n < n.factorial

/-- The radical of `m` is at most `4 ^ P(m)`, by the Chebyshev bound on primorials. -/
lemma radical_le_four_pow (m : ℕ) (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ≤ 4 ^ Nat.maxPrimeFac m := by
  refine le_trans ?_ (primorial_le_four_pow _)
  unfold primorial
  refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_maxPrimeFac hm hp' (Nat.dvd_of_mem_primeFactors hp))), hp'⟩
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2.one_le
end OMA.R_Erdos977_erdos_977_variants_factorial_R1
end
-- STEP Erdos977.erdos_977.variants.factorial.R1.H2
example : OMA.R_Erdos977_erdos_977_variants_factorial_R1.H2 := by
  unfold OMA.R_Erdos977_erdos_977_variants_factorial_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos977.erdos_977.variants.factorial.R1.H2
-- END Erdos977.erdos_977.variants.factorial.R1

-- BEGIN Erdos977.erdos_977.variants.lai.R1
section

/-! Li Lai, On the largest prime divisor of n! + 1, arXiv:2103.14894.
Use a multiplicative interval [N,(1+d)N]. Its factorials contribute
at least (1-o(1)) N log N per integer. If every largest prime factor
were small, all of that weight would be carried by primes between N and
λ(1+d)N. Applying Lai's local valuation bound on this same interval
and letting d tend to zero recovers 1+9 log 2. -/
namespace OMA.R_Erdos977_erdos_977_variants_lai_R1

open Finset Filter Real
open scoped Classical Topology

/-- The upper half of the prime number theorem on fixed proportional intervals. -/
def H1 : Prop := ∀ b : ℝ, 1<b → ∀ δ : ℝ, 0<δ → ∀ᶠ N : ℕ in atTop,
  (((Ioc N ⌊b*N⌋₊).filter Nat.Prime).card:ℝ)*log N ≤ (b-1+δ)*N

/-- Lai's bound on the sum of the p-adic orders, on a fixed proportional interval.
This is the local estimate obtained by summing Lemma 2.7 over geometric layers. -/
def H2 : Prop := ∀ d : ℝ, 0<d → d<1 → ∀ η : ℝ, 0<η → ∀ᶠ N : ℕ in atTop,
  let T := Icc N ⌊(1+d)*N⌋₊
  ∀ p : ℕ, p.Prime → N<p →
    (∑ n ∈ T, ((n.factorial+1).factorization p : ℝ)*log p) ≤
      (1/(9*log 2)+η)*T.card*(log N)^2

lemma primeDecomposition {m : ℕ} (hn : m ≠ 0) (P : Finset ℕ) (sub : m.primeFactors ⊆ P) :
    log m = ∑ p ∈ P,(m.factorization p:ℝ)*log p := by
  have eq := congrArg (fun n : ℕ => (n:ℝ)) (Nat.prod_primeFactors_pow_factorization hn)
  push_cast at eq
  calc
    log m = log (∏ p ∈ m.primeFactors,(p:ℝ)^m.factorization p) := congrArg log eq
    _ = ∑ p ∈ m.primeFactors,(m.factorization p:ℝ)*log p := by
      rw [Real.log_prod]
      · simp only [log_pow]
      · intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = _ := sum_subset sub fun p _ hp => by
      have h : p ∉ m.factorization.support := by simpa using hp
      simp [Finsupp.notMem_support_iff.mp h]

lemma factorialMass (δ : ℝ) (hd : 0<δ) :
    ∀ᶠ N : ℕ in atTop, ∀ n ≥ N,
      (1-δ)*N*log N ≤ log (n.factorial+1:ℕ) := by
  have grow := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1/δ)
  filter_upwards [grow,eventually_ge_atTop 2] with N hlog hN
  intro n hn
  have h1 : N ≠ 0 := by omega
  have st := Stirling.le_log_factorial_stirling h1
  have l0 : 0 ≤ log (2*π) := log_nonneg (by linarith [Real.pi_gt_three])
  have hδ : 1 ≤ δ*log N := by
    have := (div_le_iff₀ hd).mp (show 1/δ ≤ log N from hlog)
    linarith
  have inc : (N.factorial:ℝ) ≤ (n.factorial+1:ℕ) := by
    exact_mod_cast (Nat.factorial_le hn).trans (Nat.le_succ _)
  have incr := log_le_log (by exact_mod_cast Nat.factorial_pos N) inc
  nlinarith only [incr,st,l0,Real.log_natCast_nonneg N,
    mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α:=ℝ) N)]

lemma slack (C L : ℝ) (hL : 0<L) (hC : C<1+L) :
    ∃ a : ℝ, 1<a ∧ C<a ∧ ∃ d : ℝ, 0<d ∧ d<1 ∧
      (1/L+d)*(a*(1+d)-1+d)<1-d := by
  let a := (max C 1 + (1+L))/2
  have hm : max C 1 < 1+L := max_lt hC (by linarith)
  have av : max C 1<a := by dsimp [a];linarith
  have al : a<1+L := by dsimp [a];linarith
  refine ⟨a,(le_max_right ..).trans_lt av,(le_max_left ..).trans_lt av,?_⟩
  have init : (1/L+0)*(a*(1+0)-1+0)<1-0 := by
    simp only [add_zero,sub_zero,one_mul,mul_one,one_div]
    rw [←div_eq_inv_mul,div_lt_iff₀ hL]
    linarith
  have u : Continuous (fun z : ℝ => (1/L+z)*(a*(1+z)-1+z)) := by fun_prop
  have v : Continuous (fun z : ℝ => 1-z) := by fun_prop
  have ev : ∀ᶠ z : ℝ in 𝓝 0,(1/L+z)*(a*(1+z)-1+z)<1-z := u.continuousAt.eventually_lt v.continuousAt init
  obtain ⟨e,he,ball⟩ := Metric.eventually_nhds_iff.mp ev
  let z := min (e/2) (1/2)
  have z0 : 0<z := lt_min (by positivity) (by norm_num)
  refine ⟨z,z0,lt_of_le_of_lt (min_le_right ..) (by norm_num),ball ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos z0]
  exact (min_le_left ..).trans_lt (by linarith)
end OMA.R_Erdos977_erdos_977_variants_lai_R1
end
-- STEP Erdos977.erdos_977.variants.lai.R1.H1
example : OMA.R_Erdos977_erdos_977_variants_lai_R1.H1 := by
  unfold OMA.R_Erdos977_erdos_977_variants_lai_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos977.erdos_977.variants.lai.R1.H1
-- STEP Erdos977.erdos_977.variants.lai.R1.H2
example : OMA.R_Erdos977_erdos_977_variants_lai_R1.H2 := by
  unfold OMA.R_Erdos977_erdos_977_variants_lai_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos977.erdos_977.variants.lai.R1.H2
-- END Erdos977.erdos_977.variants.lai.R1

-- BEGIN Erdos978.erdos_978.variants.sub_two.R1
section

/-! A finite sieve modulo the product of the small prime powers supplies residue
classes. Counting their translates in complete periods gives a lower bound in a
dyadic interval. The large-prime estimate counts all inputs lost above the cutoff.

For the analytic background, see T. D. Browning,
[*Power-free values of polynomials*](https://doi.org/10.1007/s00013-011-0224-7) (2011). -/

namespace OMA.R_Erdos978_erdos_978_variants_sub_two_R1

open scoped Classical

/-- A positive fraction of each period survives all primes up to the cutoff.
The denominator bound is chosen before the cutoff. -/
def H1 : Prop :=
  ∀ (f : Polynomial ℤ), Irreducible f → 9 ≤ f.natDegree →
    let k := f.natDegree - 2
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ^ k ∣ f.eval (n : ℤ)) →
    ∃ C : ℕ, 0 < C ∧ ∀ Y : ℕ,
      let primes := (Finset.range (Y + 1)).filter Nat.Prime
      let Q := ∏ p ∈ primes, p ^ k
      Q ≤ C * ((Finset.range Q).filter fun (r : ℕ) =>
        ∀ p : ℕ, p.Prime → p ≤ Y → ¬ (p : ℤ) ^ k ∣ f.eval (r : ℤ)).card

/-- For every reciprocal accuracy, fix a cutoff after which the excluded inputs
have less than that fraction of every sufficiently large dyadic interval. -/
def H2 : Prop :=
  ∀ (f : Polynomial ℤ), Irreducible f → 9 ≤ f.natDegree →
    let k := f.natDegree - 2
    ∀ A : ℕ, 0 < A → ∃ Y N₀ : ℕ, ∀ N ≥ N₀,
      A * ((Finset.Ico N (2 * N)).filter fun (n : ℕ) =>
        ∃ p : ℕ, p.Prime ∧ Y < p ∧ (p : ℤ) ^ k ∣ f.eval (n : ℤ)).card < N

/-- Lift the surviving residues through a whole number of periods. -/
lemma count_complete_periods (P : ℕ → Prop) (Q m : ℕ) (hQ : 0 < Q)
    (hshift : ∀ i r : ℕ, P r → P (i * Q + r)) :
    m * ((Finset.range Q).filter P).card ≤
      ((Finset.Ico (m * Q) (2 * (m * Q))).filter P).card := by
  classical
  let R := (Finset.range Q).filter P
  let grid := (Finset.range m) ×ˢ R
  let G := (Finset.Ico (m * Q) (2 * (m * Q))).filter P
  let index : ℕ × ℕ → ℕ := fun z => (m + z.1) * Q + z.2
  have residue_lt {r : ℕ} (hr : r ∈ R) : r < Q :=
    Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hc : grid.card ≤ G.card := by
    apply Finset.card_le_card_of_injOn index
    · rintro ⟨i, r⟩ h
      obtain ⟨hi, hr⟩ := Finset.mem_product.mp h
      have him := Finset.mem_range.mp hi
      have hl : m * Q ≤ (m + i) * Q + r := by
        rw [Nat.add_mul]
        omega
      have hh : (m + i) * Q + r < 2 * (m * Q) := calc
        _ < (m + i) * Q + Q := Nat.add_lt_add_left (residue_lt hr) _
        _ = (m + i + 1) * Q := by ring
        _ ≤ (m + m) * Q := Nat.mul_le_mul_right Q (by omega)
        _ = _ := by ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hl, hh⟩,
        hshift (m + i) r (Finset.mem_filter.mp hr).2⟩
    · rintro ⟨i, r⟩ hx ⟨j, s⟩ hy he
      change (m + i) * Q + r = (m + j) * Q + s at he
      have hr := residue_lt (Finset.mem_product.mp hx).2
      have hs := residue_lt (Finset.mem_product.mp hy).2
      have hrs : r = s := by
        simpa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] using congrArg (fun x => x % Q) he
      subst s
      have hij := Nat.eq_of_mul_eq_mul_right hQ (Nat.add_right_cancel he)
      exact Prod.ext (by omega) rfl
  simpa [grid, R, G] using hc

lemma avoid_prime_on_shift (f : Polynomial ℤ) (k p Q i r : ℕ) (hdiv : p ^ k ∣ Q)
    (hr : ¬ (p : ℤ) ^ k ∣ f.eval (r : ℤ)) :
    ¬ (p : ℤ) ^ k ∣ f.eval ((i * Q + r : ℕ) : ℤ) := by
  intro hd
  have hz : i * Q ≡ 0 [MOD p ^ k] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdiv i)
  have he : i * Q + r ≡ r [MOD p ^ k] := by simpa only [zero_add] using hz.add_right r
  have hdiff : (p : ℤ) ^ k ∣ (r : ℤ) - ((i * Q + r : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow] using he.dvd
  have hval := hdiff.trans (Polynomial.sub_dvd_eval_sub (r : ℤ) ((i * Q + r : ℕ) : ℤ) f)
  exact hr (by simpa only [sub_add_cancel] using dvd_add hval hd)

lemma powerfree_of_avoid_primes {a : ℤ} {k : ℕ}
    (h : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ a) : Powerfree k a := by
  intro x hx
  by_contra hu
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (mt Int.isUnit_iff_natAbs_eq.mpr hu)
  exact h p hp ((pow_dvd_pow_of_dvd (Int.natCast_dvd.mpr hpx) k).trans hx)

/-- It suffices to beat the explicit finite-sieve count at one fixed cutoff on
arbitrarily late complete blocks. The tail counts every hit in the block, including
hits among residues that the finite sieve already excludes. -/
lemma infinite_of_tail_below_period_count (f : Polynomial ℤ) (k Y Q : ℕ) (hQ : 0 < Q)
    (hperiod : ∀ p : ℕ, p.Prime → p ≤ Y → p ^ k ∣ Q)
    (htail :
      let R := (Finset.range Q).filter fun (r : ℕ) =>
        ∀ p : ℕ, p.Prime → p ≤ Y → ¬ (p : ℤ) ^ k ∣ f.eval (r : ℤ)
      ∀ L : ℕ, ∃ m : ℕ, L < m * Q ∧
        ((Finset.Ico (m * Q) (2 * (m * Q))).filter fun (n : ℕ) =>
          ∃ p : ℕ, p.Prime ∧ Y < p ∧ (p : ℤ) ^ k ∣ f.eval (n : ℤ)).card < m * R.card) :
    {n : ℕ | Powerfree k (f.eval (n : ℤ))}.Infinite := by
  classical
  let survives (n : ℕ) := ∀ p : ℕ, p.Prime → p ≤ Y → ¬ (p : ℤ) ^ k ∣ f.eval (n : ℤ)
  have shift (i r : ℕ) (hr : survives r) : survives (i * Q + r) := by
    intro p hp hpY
    exact avoid_prime_on_shift f k p Q i r (hperiod p hp hpY) (hr p hp hpY)
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨m, hL, hloss⟩ := htail L
  let N := m * Q
  let G := (Finset.Ico N (2 * N)).filter survives
  let B := (Finset.Ico N (2 * N)).filter fun (n : ℕ) =>
    ∃ p : ℕ, p.Prime ∧ Y < p ∧ (p : ℤ) ^ k ∣ f.eval (n : ℤ)
  have hgap : B.card < G.card :=
    hloss.trans_le (count_complete_periods survives Q m hQ shift)
  obtain ⟨n, hnG, hnB⟩ := Finset.exists_mem_notMem_of_card_lt_card hgap
  obtain ⟨hnI, hnsmall⟩ := Finset.mem_filter.mp hnG
  refine ⟨n, powerfree_of_avoid_primes ?_, hL.trans_le (Finset.mem_Ico.mp hnI).1⟩
  intro p hp hdiv
  by_cases hpY : p ≤ Y
  · exact hnsmall p hp hpY hdiv
  · exact hnB (Finset.mem_filter.mpr ⟨hnI, p, hp, Nat.lt_of_not_ge hpY, hdiv⟩)
end OMA.R_Erdos978_erdos_978_variants_sub_two_R1
end
-- STEP Erdos978.erdos_978.variants.sub_two.R1.H1
example : OMA.R_Erdos978_erdos_978_variants_sub_two_R1.H1 := by
  unfold OMA.R_Erdos978_erdos_978_variants_sub_two_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos978.erdos_978.variants.sub_two.R1.H1
-- END Erdos978.erdos_978.variants.sub_two.R1

import Mathlib
import FormalConjectures.ErdosProblems.«551»
import FormalConjectures.ErdosProblems.«552»
import FormalConjectures.ErdosProblems.«554»
import FormalConjectures.ErdosProblems.«556»
import FormalConjectures.ErdosProblems.«560»
import FormalConjectures.ErdosProblems.«562»
import FormalConjectures.ErdosProblems.«564»
import FormalConjectures.ErdosProblems.«573»
set_option maxHeartbeats 40000

-- BEGIN Erdos551.erdos_551.variants.sufficiently_large.R2
section

-- Reduction Erdos551.erdos_551.variants.sufficiently_large.R2 of Erdős Problem 551 — sufficiently large
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The identity `R(C_k, K_n) = (k-1)(n-1)+1` is an equality of natural numbers, so it splits into
-- the two inequalities. The lower bound is elementary: in a graph on fewer than `(k-1)(n-1)+1`
-- vertices, `n-1` disjoint cliques of size `k-1` contain no `C_k`, while their complement is
-- `(k-1)`-partite and so contains no `K_n`. The upper bound is the content of the theorem: every
-- graph on `(k-1)(n-1)+1` vertices has a `C_k` or its complement has a `K_n`.

namespace OMA.R_Erdos551_erdos_551_variants_sufficiently_large_R2

open SimpleGraph Filter

/-- The lower bound: `(k-1)(n-1)+1 ≤ R(C_k, K_n)` for all `k ≥ n`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ k →
    (k - 1) * (n - 1) + 1 ≤
      graphRamsey (cycleGraph k) (completeGraph (Fin n))

/-- The upper bound: every graph on `(k-1)(n-1)+1` vertices contains a `C_k` or its complement
contains a `K_n`, for all `k ≥ n` and all large `n`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ k →
    graphRamsey (cycleGraph k) (completeGraph (Fin n)) ≤
      (k - 1) * (n - 1) + 1
end OMA.R_Erdos551_erdos_551_variants_sufficiently_large_R2
end
-- STEP Erdos551.erdos_551.variants.sufficiently_large.R2.H1
example : OMA.R_Erdos551_erdos_551_variants_sufficiently_large_R2.H1 := by
  unfold OMA.R_Erdos551_erdos_551_variants_sufficiently_large_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos551.erdos_551.variants.sufficiently_large.R2.H1
-- STEP Erdos551.erdos_551.variants.sufficiently_large.R2.H2
example : OMA.R_Erdos551_erdos_551_variants_sufficiently_large_R2.H2 := by
  unfold OMA.R_Erdos551_erdos_551_variants_sufficiently_large_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos551.erdos_551.variants.sufficiently_large.R2.H2
-- END Erdos551.erdos_551.variants.sufficiently_large.R2

-- BEGIN Erdos552.erdos_552.parts.ii.R1
section

/-!
# A jump-count criterion for the four-cycle versus star problem

Between integer arguments Chen's bound permits increments of zero, one or two.
In an interval ending at a prime square, Parsons' exact value anchors their sum.
The remaining problem is a signed count of the exceptional steps of size zero and two.
The interval may be restricted to the first prime square above its left endpoint.
-/

namespace OMA.R_Erdos552_erdos_552_parts_ii_R1
open SimpleGraph Finset
open scoped Classical

/-- Parsons' prime-square values, supplying the endpoint for each count. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin (p^2))) = p^2+p+1

/-- Monotonicity and Chen's upper bound on the single-step increment. -/
def H2 : Prop :=
  let f := fun n : ℕ => graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))
  ∀ n : ℕ, 1 ≤ n → f n ≤ f (n+1) ∧ f (n+1) ≤ f n + 2

/-- In a prime-square interval count the double jumps and stationary steps.
Only the first prime square above the proposed index needs to be tested. -/
def H3 : Prop :=
  let f := fun n : ℕ => graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))
  ∀ K B : ℕ, ∃ n p : ℕ, B < n ∧ p.Prime ∧ n ≤ p^2 ∧
    (∀ r : ℕ, r.Prime → n ≤ r^2 → p ≤ r) ∧
    ((Ico n (p^2)).filter (fun i => f (i+1) = f i)).card + p + K + 1 ≤
      ((Ico n (p^2)).filter (fun i => f (i+1) = f i+2)).card + Nat.sqrt n

theorem count_jumps (f : ℕ → ℕ) (a b : ℕ) (pos : 1 ≤ a) (ab : a ≤ b)
    (step : ∀ i, 1 ≤ i → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+2) :
    f b + ((Ico a b).filter (fun i => f (i+1) = f i)).card + a =
    f a + b + ((Ico a b).filter (fun i => f (i+1) = f i+2)).card := by
  induction b, ab using Nat.le_induction with
  | base => simp [add_comm]
  | succ b hab ih =>
    have next : Ico a (b+1) = insert b (Ico a b) := by
      rw [Ico_add_one_right_eq_Icc, Ico_insert_right hab]
    have notin : b ∉ Ico a b := by simp
    obtain ⟨lo,hi⟩ := step b (by omega)
    have cases : f (b+1)=f b ∨ f (b+1)=f b+1 ∨ f (b+1)=f b+2 := by omega
    rcases cases with h|h|h <;> rw [next] <;>
      simp [Finset.filter_insert,h,notin] at * <;> omega
end OMA.R_Erdos552_erdos_552_parts_ii_R1
end
-- STEP Erdos552.erdos_552.parts.ii.R1.H1
example : OMA.R_Erdos552_erdos_552_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos552_erdos_552_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos552.erdos_552.parts.ii.R1.H1
-- STEP Erdos552.erdos_552.parts.ii.R1.H2
example : OMA.R_Erdos552_erdos_552_parts_ii_R1.H2 := by
  unfold OMA.R_Erdos552_erdos_552_parts_ii_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos552.erdos_552.parts.ii.R1.H2
-- END Erdos552.erdos_552.parts.ii.R1

-- BEGIN Erdos554.erdos_554.R1
section

/-! Ported the analytic comparison of AItoBit/erdos554-lean@ed5a8df604b7 under Apache-2.0.
The cycle upper estimate is due to Axenovich, Cames van Batenburg, Janzer, Michel and
Rundström. The triangle lower estimate is due to OpenAI (ten-proofs@94bc0feb6a9f).
This reduction separates the still-unresolved cycle lengths five and seven. -/

open Filter
open scoped Topology

namespace Bound554

/-- Exponential upper and lower bounds with separated bases force the ratio to zero. -/
theorem ratio_tendsto_zero_of_geometric_bounds
    (f g u v : ℕ → ℝ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (h : ∀ᶠ k in atTop, 0 ≤ f k ∧ 0 ≤ u k ∧ 0 < v k ∧
      f k ≤ u k ^ k ∧ v k ^ k ≤ g k ∧ u k / v k ≤ q) :
    Tendsto (fun k ↦ f k / g k) atTop (𝓝 0) := by
  have hnonneg : ∀ᶠ k in atTop, 0 ≤ f k / g k := by
    filter_upwards [h] with k hk
    exact div_nonneg hk.1 (le_trans (pow_nonneg hk.2.2.1.le _) hk.2.2.2.2.1)
  apply squeeze_zero' hnonneg _ (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁)
  filter_upwards [h] with k hk
  calc
    f k / g k ≤ u k ^ k / v k ^ k :=
      div_le_div₀ (pow_nonneg hk.2.1 _) hk.2.2.2.1
        (pow_pos hk.2.2.1 _) hk.2.2.2.2.1
    _ = (u k / v k) ^ k := (div_pow _ _ _).symm
    _ ≤ q ^ k := pow_le_pow_left₀ (div_nonneg hk.2.1 hk.2.2.1.le) hk.2.2.2.2.2 k

/-- It suffices for the ratio of the bases in exponential bounds to tend to zero. -/
theorem ratio_tendsto_zero_of_base_ratio
    (f g u v : ℕ → ℝ)
    (h : ∀ᶠ k in atTop, 0 ≤ f k ∧ 0 ≤ u k ∧ 0 < v k ∧
      f k ≤ u k ^ k ∧ v k ^ k ≤ g k)
    (huv : Tendsto (fun k ↦ u k / v k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ f k / g k) atTop (𝓝 0) := by
  apply ratio_tendsto_zero_of_geometric_bounds f g u v
    (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hsmall : ∀ᶠ k in atTop, u k / v k < (1 / 2 : ℝ) :=
    huv.eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [h, hsmall] with k hk hks
  exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2, hks.le⟩


end Bound554

namespace Bound554

theorem base_ratio_tendsto_zero {a c r s : ℝ} (hc : 0 < c) (hrs : r < s) :
    Tendsto (fun k : ℕ ↦ a * (k : ℝ) ^ r /
      (c * (k : ℝ) ^ s / Real.log k)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (sub_pos.mpr hrs)).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  have heq : (fun k : ℕ ↦ a * (k : ℝ) ^ r /
      (c * (k : ℝ) ^ s / Real.log k)) =ᶠ[atTop]
      (fun k : ℕ ↦ (a / c) * (Real.log k / (k : ℝ) ^ (s - r))) := by
    filter_upwards [eventually_gt_atTop 1] with k hk
    have hx : 1 < (k : ℝ) := by exact_mod_cast hk
    rw [Real.rpow_sub (lt_trans zero_lt_one hx) s r]
    have hpr := (Real.rpow_pos_of_pos (lt_trans zero_lt_one hx) r).ne'
    have hps := (Real.rpow_pos_of_pos (lt_trans zero_lt_one hx) s).ne'
    have hl := (Real.log_pos hx).ne'
    field_simp [hc.ne', hpr, hps, hl]
  have h' : Tendsto (fun k : ℕ => (a / c) *
      (Real.log k / (k : ℝ) ^ (s - r))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using h.const_mul (a / c)
  exact h'.congr' heq.symm

theorem ratio_tendsto_zero_of_power_log_bounds
    (f g : ℕ → ℝ) {a c r s : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hrs : r < s)
    (h : ∀ᶠ k in atTop, 0 ≤ f k ∧
      f k ≤ a ^ k * (k : ℝ) ^ ((k : ℝ) * r) ∧
      (c * (k : ℝ) ^ s / Real.log k) ^ k ≤ g k) :
    Tendsto (fun k ↦ f k / g k) atTop (𝓝 0) := by
  apply ratio_tendsto_zero_of_base_ratio f g
    (fun k ↦ a * (k : ℝ) ^ r) (fun k ↦ c * (k : ℝ) ^ s / Real.log k)
  · filter_upwards [h, eventually_gt_atTop 1] with k hk hk₁
    have hx : 1 < (k : ℝ) := by exact_mod_cast hk₁
    refine ⟨hk.1, mul_nonneg ha (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      div_pos (mul_pos hc (Real.rpow_pos_of_pos (lt_trans zero_lt_one hx) _))
        (Real.log_pos hx), ?_, hk.2.2⟩
    simpa [mul_pow, mul_comm (k : ℝ) r, Real.rpow_mul_natCast (Nat.cast_nonneg k)]
      using hk.2.1
  · exact base_ratio_tendsto_zero hc hrs

theorem ratio_tendsto_zero_for_n_ge_four
    (f g : ℕ → ℝ) {n : ℕ} (hn : 4 ≤ n) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ k in atTop, 0 ≤ f k ∧
      f k ≤ (4 * (n : ℝ)) ^ k * (k : ℝ) ^ ((k : ℝ) / n) ∧
      (c * (k : ℝ) ^ (1 / 3 : ℝ) / Real.log k) ^ k ≤ g k) :
    Tendsto (fun k ↦ f k / g k) atTop (𝓝 0) := by
  have hn' : (3 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 3 < 4) hn)
  apply ratio_tendsto_zero_of_power_log_bounds f g
    (a := 4 * (n : ℝ)) (r := 1 / (n : ℝ)) (s := 1 / 3)
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hc
    (one_div_lt_one_div_of_lt (by norm_num) hn')
  simpa [div_eq_mul_inv] using h


end Bound554

namespace OMA.R_Erdos554_erdos_554_R1
open Filter SimpleGraph
open scoped Topology

/-- The two short odd cycles for which the known exponents do not separate. -/
def H1 : Prop := ∀ n : ℕ, n = 2 ∨ n = 3 →
  Tendsto (fun k : ℕ => (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) /
    (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ)) atTop (𝓝 0)

/-- The long-cycle bound of Axenovich, Cames van Batenburg, Janzer, Michel and Rundström,
with the additive one absorbed in the exponential base. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ᶠ k : ℕ in atTop,
  (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) ≤
    (4 * (n : ℝ)) ^ k * (k : ℝ) ^ ((k : ℝ) / n)

/-- The explicit triangle lower bound from OpenAI's multicolor Ramsey construction. -/
def H3 : Prop := ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
  (c * (k : ℝ) ^ (1 / 3 : ℝ) / Real.log k) ^ k ≤
    (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ)
end OMA.R_Erdos554_erdos_554_R1
end
-- STEP Erdos554.erdos_554.R1.H2
example : OMA.R_Erdos554_erdos_554_R1.H2 := by
  unfold OMA.R_Erdos554_erdos_554_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos554.erdos_554.R1.H2
-- STEP Erdos554.erdos_554.R1.H3
example : OMA.R_Erdos554_erdos_554_R1.H3 := by
  unfold OMA.R_Erdos554_erdos_554_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos554.erdos_554.R1.H3
-- END Erdos554.erdos_554.R1

-- BEGIN Erdos554.erdos_554.variants.jenssen_skokan.R1
section

/-! The multicolour Ramsey number of a long odd cycle, R_k(C_(2n+1)) = n 2^k + 1 for large n,
split into its two halves. The upper bound is the theorem of Jenssen and Skokan, Exact Ramsey
numbers of odd cycles via nonlinear optimisation, Adv. Math. 376 (2021). The lower bound holds
for all n and k and comes from the classical colouring by binary labels on blocks of 2n
vertices; it is the catalogue's Erdos554.erdos_554.variants.lower_bound. -/

namespace OMA.R_Erdos554_erdos_554_variants_jenssen_skokan_R1
open Filter SimpleGraph

/-- Jenssen and Skokan: the upper bound for large n. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → ∀ᶠ n : ℕ in atTop,
  multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤ n * 2 ^ k + 1

/-- The classical lower bound, for all n and k. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
  n * 2 ^ k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1))
end OMA.R_Erdos554_erdos_554_variants_jenssen_skokan_R1
end
-- STEP Erdos554.erdos_554.variants.jenssen_skokan.R1.H1
example : OMA.R_Erdos554_erdos_554_variants_jenssen_skokan_R1.H1 := by
  unfold OMA.R_Erdos554_erdos_554_variants_jenssen_skokan_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos554.erdos_554.variants.jenssen_skokan.R1.H1
-- STEP Erdos554.erdos_554.variants.jenssen_skokan.R1.H2
example : OMA.R_Erdos554_erdos_554_variants_jenssen_skokan_R1.H2 := by
  unfold OMA.R_Erdos554_erdos_554_variants_jenssen_skokan_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos554.erdos_554.variants.jenssen_skokan.R1.H2
-- END Erdos554.erdos_554.variants.jenssen_skokan.R1

-- BEGIN Erdos556.erdos_556.R1
section

-- Reduction Erdos556.erdos_556.R1 of Erdős Problem 556
-- Credit: @sntntHb
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split by the length n of the cycle (the bound is R(C_n; 3) ≤ 4n - 3 for n ≥ 4):
-- * H1, n = 4: every 3-colouring of the edges of K_13 has a monochromatic C_4. This has an
--   elementary proof (Bialostocki–Schönheim style double counting): in a C_4-free colour two
--   vertices share at most one neighbour, so the sum of d(d-1) over vertices is at most 13·12 per
--   colour, while the three degrees at a vertex sum to 12, forcing every colour to be 4-regular
--   with every pair having exactly one common neighbour; then the edges split into triangles,
--   but 26 edges is not a multiple of 3. A Lean proof of H1 is ready and will be sent as a step.
-- * H2, 5 ≤ n ≤ 8: the known small values R(C_5;3) = 17, R(C_6;3) = 12, R(C_7;3) = 25,
--   R(C_8;3) = 16 (Radziszowski, Small Ramsey Numbers, DS1, Table XII), all ≤ 4n - 3; a finite
--   but large computation (or the computer-free proof of Faudree–Schelten–Schiermeyer for n = 7).
-- * H3, n ≥ 9: the genuinely open range (R(C_9;3) ≤ 33 is the first unknown case); known for
--   large n by Kohayakawa–Simonovits–Skokan / Jenssen–Skokan (odd) and Benevides–Skokan (even).

namespace OMA.R_Erdos556_erdos_556_R1

open SimpleGraph

/-- n = 4: every 3-colouring of the edges of K_13 contains a monochromatic 4-cycle. -/
def H1 : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 13),
    (⊤ : SimpleGraph (Fin 13)).IsEdgeColouring c → ∃ i, cycleGraph 4 ⊑ c i

/-- 5 ≤ n ≤ 8: the known small cases. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 8 →
    ∀ c : Fin 3 → SimpleGraph (Fin (4 * n - 3)),
      (⊤ : SimpleGraph (Fin (4 * n - 3))).IsEdgeColouring c → ∃ i, cycleGraph n ⊑ c i

/-- n ≥ 9: the open range. -/
def H3 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    ∀ c : Fin 3 → SimpleGraph (Fin (4 * n - 3)),
      (⊤ : SimpleGraph (Fin (4 * n - 3))).IsEdgeColouring c → ∃ i, cycleGraph n ⊑ c i
end OMA.R_Erdos556_erdos_556_R1
end
-- STEP Erdos556.erdos_556.R1.H1
example : OMA.R_Erdos556_erdos_556_R1.H1 := by
  unfold OMA.R_Erdos556_erdos_556_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos556.erdos_556.R1.H1
-- END Erdos556.erdos_556.R1

-- BEGIN Erdos556.erdos_556.variants.kss_large_odd.R1
section

-- Reduction Erdos556.erdos_556.variants.kss_large_odd.R1 of Erdős Problem 556 — kss large odd
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos556_erdos_556_variants_kss_large_odd_R1

open Filter SimpleGraph

def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, Odd n → multicolourRamsey (cycleGraph n) 3 ≤ 4 * n - 3

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, Odd n → 4 * n - 3 ≤ multicolourRamsey (cycleGraph n) 3
end OMA.R_Erdos556_erdos_556_variants_kss_large_odd_R1
end
-- STEP Erdos556.erdos_556.variants.kss_large_odd.R1.H1
example : OMA.R_Erdos556_erdos_556_variants_kss_large_odd_R1.H1 := by
  unfold OMA.R_Erdos556_erdos_556_variants_kss_large_odd_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos556.erdos_556.variants.kss_large_odd.R1.H1
-- STEP Erdos556.erdos_556.variants.kss_large_odd.R1.H2
example : OMA.R_Erdos556_erdos_556_variants_kss_large_odd_R1.H2 := by
  unfold OMA.R_Erdos556_erdos_556_variants_kss_large_odd_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos556.erdos_556.variants.kss_large_odd.R1.H2
-- END Erdos556.erdos_556.variants.kss_large_odd.R1

-- BEGIN Erdos556.erdos_556.variants.luczak_asymptotic.R1
section

/-! The large even and odd cycle embedding bounds imply Łuczak’s asymptotic upper bound. -/

namespace OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R1

open Filter SimpleGraph

/- The upper-bound half of the large even cycle theorem of Benevides and
Skokan. The colors are given as three spanning subgraphs of a complete graph. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n →
    ∀ c : Fin 3 → SimpleGraph (Fin (2 * n)),
      (⊤ : SimpleGraph (Fin (2 * n))).IsEdgeColouring c →
      ∃ i, (cycleGraph n).IsContained (c i)

/- The upper-bound half of the large odd cycle theorem of Kohayakawa,
Simonovits and Skokan. The lower-bound construction is unnecessary here. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, Odd n →
    ∀ c : Fin 3 → SimpleGraph (Fin (4 * n - 3)),
      (⊤ : SimpleGraph (Fin (4 * n - 3))).IsEdgeColouring c →
      ∃ i, (cycleGraph n).IsContained (c i)
end OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R1
end
-- STEP Erdos556.erdos_556.variants.luczak_asymptotic.R1.H2
example : OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R1.H2 := by
  unfold OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos556.erdos_556.variants.luczak_asymptotic.R1.H2
-- END Erdos556.erdos_556.variants.luczak_asymptotic.R1

-- BEGIN Erdos556.erdos_556.variants.luczak_asymptotic.R2
section

-- Reduction Erdos556.erdos_556.variants.luczak_asymptotic.R2 of Erdős Problem 556 — luczak asymptotic
-- Credit: @PanPapag
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2

-- The merged even-cycle proof gives H1 by specializing its slack to one.
-- Hanan Beer's odd-cycle formalization in PR 7648 gives H2 from the sharper
-- equality 4*n-3 of Kohayakawa, Simonovits and Skokan.
open Filter SimpleGraph

def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → multicolourRamsey (cycleGraph n) 3 ≤ 4*n

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, Odd n → multicolourRamsey (cycleGraph n) 3 ≤ 4*n
end OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2
end
-- STEP Erdos556.erdos_556.variants.luczak_asymptotic.R2.H1
example : OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2.H1 := by
  unfold OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos556.erdos_556.variants.luczak_asymptotic.R2.H1
-- STEP Erdos556.erdos_556.variants.luczak_asymptotic.R2.H2
example : OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2.H2 := by
  unfold OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos556.erdos_556.variants.luczak_asymptotic.R2.H2
-- END Erdos556.erdos_556.variants.luczak_asymptotic.R2

-- BEGIN Erdos560.erdos_560.variants.conlon_fox_wigderson.R1
section

/-! Conlon, Fox and Wigderson conjecture that the size Ramsey number of K_{n,n} is of order
n^3 2^n. The upper bound of this order is the theorem of Erdős, Faudree, Rousseau and Schelp
and of Nešetřil and Rödl, with the explicit constant 3/2; it is the catalogue's solved variant
Erdos560.erdos_560.variants.upper_bound. The lower bound of order n^3 2^n is the open part: the
best known lower bound, of Erdős and Rousseau, is of order n^2 2^n. -/

namespace OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1

open Filter Asymptotics SimpleGraph

/-- The known upper bound: the size Ramsey number of K_{n,n} is O(n^3 2^n). -/
def H1 : Prop :=
  (fun n : ℕ ↦ ((sizeRamsey (completeBipartiteGraph (Fin n) (Fin n))
    (completeBipartiteGraph (Fin n) (Fin n)) : ℕ) : ℝ)) =O[atTop]
    (fun n : ℕ ↦ (n : ℝ) ^ 3 * 2 ^ n)

/-- The open lower bound of the same order. -/
def H2 : Prop :=
  (fun n : ℕ ↦ (n : ℝ) ^ 3 * 2 ^ n) =O[atTop]
    (fun n : ℕ ↦ ((sizeRamsey (completeBipartiteGraph (Fin n) (Fin n))
      (completeBipartiteGraph (Fin n) (Fin n)) : ℕ) : ℝ))
end OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1
end
-- STEP Erdos560.erdos_560.variants.conlon_fox_wigderson.R1.H1
example : OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1.H1 := by
  unfold OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos560.erdos_560.variants.conlon_fox_wigderson.R1.H1
-- END Erdos560.erdos_560.variants.conlon_fox_wigderson.R1

-- BEGIN Erdos562.erdos_562.R1
section

/-! The iterated logarithm of the hypergraph Ramsey number R_r(n) is conjectured to be of order
n for every r >= 3. The upper bound is the theorem of Erdős and Rado (Combinatorial theorems on
classifications of subsets of a given set, Proc. London Math. Soc. 1952): the stepping-up
inequality R_r(n) <= 2 ^ (R_{r-1}(n-1) ^ (r-1)) iterated down to graphs gives a tower of height r
in n. The lower bound is the open part: the stepping-up lemma of Erdős and Hajnal only gives a
tower of height r - 1, and already for r = 3 the lower bound 2 ^ (2 ^ (c n)) is the well-known
open problem. -/

namespace OMA.R_Erdos562_erdos_562_R1

open Filter Asymptotics

/-- Erdős and Rado: the (r-1)-fold iterated logarithm of R_r(n) is O(n). -/
def H1 : Prop :=
  ∀ r ≥ 3, (fun n : ℕ ↦ Real.log^[r - 1] (Combinatorics.hypergraphRamsey r n : ℝ)) =O[atTop]
    (fun n : ℕ ↦ (n : ℝ))

/-- The open lower bound: n is O of the (r-1)-fold iterated logarithm of R_r(n). -/
def H2 : Prop :=
  ∀ r ≥ 3, (fun n : ℕ ↦ (n : ℝ)) =O[atTop]
    (fun n : ℕ ↦ Real.log^[r - 1] (Combinatorics.hypergraphRamsey r n : ℝ))
end OMA.R_Erdos562_erdos_562_R1
end
-- STEP Erdos562.erdos_562.R1.H1
example : OMA.R_Erdos562_erdos_562_R1.H1 := by
  unfold OMA.R_Erdos562_erdos_562_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos562.erdos_562.R1.H1
-- END Erdos562.erdos_562.R1

-- BEGIN Erdos564.erdos_564.R2
section

-- Reduction Erdos564.erdos_564.R2 of Erdős Problem 564
-- Credit: @tamoghnokandar
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 is a KNOWN theorem (Erdős–Hajnal stepping-up lemma; Erdős, Hajnal, Máté, Rado 1984):
-- with FOUR colours the 3-uniform Ramsey number is doubly exponential. It is a formalisation
-- task, not an open problem (the three-colour analogue used in R1 is itself open).
-- H2 carries the whole open difficulty: at the two-colour threshold R_3(n), four colours still
-- force a monochromatic set of linear size. Since the four-colour number is at most doubly
-- exponential (Erdős–Rado), H2 is equivalent to the conjecture, so nothing is lost.

namespace OMA.R_Erdos564_erdos_564_R2

open Filter Combinatorics

/-- Four-colour tower lower bound: if every 4-colouring of the triples of `Fin m` has a
monochromatic `k`-set, then `m ≥ 2 ^ 2 ^ (a k)` (for all large `k`). Known. -/
def H1 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
    (∀ f : Finset (Fin m) → Fin 4, ∃ S : Finset (Fin m), S.card = k ∧
      ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    (2 : ℝ) ^ (2 : ℝ) ^ (a * k) ≤ m

/-- Two colours versus four: on `R_3(n)` vertices every 4-colouring of the triples has a
monochromatic set of size at least `d n`. Open; equivalent to the conjecture. -/
def H2 : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, d * n ≤ k ∧
    ∀ f : Finset (Fin (hypergraphRamsey 3 n)) → Fin 4,
      ∃ S : Finset (Fin (hypergraphRamsey 3 n)), S.card = k ∧
        ∃ b : Fin 4, ∀ e : Finset (Fin (hypergraphRamsey 3 n)),
          e ⊆ S → e.card = 3 → f e = b
end OMA.R_Erdos564_erdos_564_R2
end
-- STEP Erdos564.erdos_564.R2.H1
example : OMA.R_Erdos564_erdos_564_R2.H1 := by
  unfold OMA.R_Erdos564_erdos_564_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos564.erdos_564.R2.H1
-- END Erdos564.erdos_564.R2

-- BEGIN Erdos573.erdos_573.R1
section

/-! Erdős and Simonovits ask whether ex(n; {C_3, C_4}) ~ (n/2)^(3/2). The asymptotic lower bound
is known: forbidding C_4 and all odd cycles is more restrictive than forbidding C_3 and C_4, and
that extremal number is ~ (n/2)^(3/2) by Kővári, Sós and Turán and the finite-geometry
constructions (the catalogue's solved variant Erdos573.erdos_573.variants.kst). The matching
asymptotic upper bound is the open part. -/

namespace OMA.R_Erdos573_erdos_573_R1

open Filter Asymptotics

/-- The known asymptotic lower bound. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (1 - ε) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ) ≤ (Erdos573.cycleExtremalNumber {3, 4} n : ℝ)

/-- The open asymptotic upper bound. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Erdos573.cycleExtremalNumber {3, 4} n : ℝ) ≤ (1 + ε) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ)
end OMA.R_Erdos573_erdos_573_R1
end
-- STEP Erdos573.erdos_573.R1.H1
example : OMA.R_Erdos573_erdos_573_R1.H1 := by
  unfold OMA.R_Erdos573_erdos_573_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos573.erdos_573.R1.H1
-- END Erdos573.erdos_573.R1

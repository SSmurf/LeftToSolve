import Mathlib
import FormalConjectures.GreensOpenProblems.«87»
import FormalConjectures.GreensOpenProblems.«91»
import FormalConjectures.GreensOpenProblems.«92»
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic
set_option maxHeartbeats 40000

-- BEGIN Green87.green_87.variants.exists_tendsto.R1
section

/-! # Conditioning on the cycle containing a distinguished point -/
-- Credit: @steveDOTdigital
namespace OMA.R_Green87_green_87_variants_exists_tendsto_R1
open Finset Filter
open scoped Topology

-- Cycles longer than k leave the event entirely on the remaining points.
-- Only the at most k short cycle lengths can change the count.
def H1 : Prop := ∀ k n : ℕ,
    |(n : ℝ) * Green87.i n k - ∑ j ∈ range n, Green87.i j k| ≤ k

-- Consecutive running means then differ by a summable O(1/n²) error.
def H2 : Prop := ∀ (a : ℕ → ℝ) (C : ℝ), 0 ≤ C →
    (∀ n : ℕ, |(n : ℝ) * a n - ∑ j ∈ range n, a j| ≤ C) →
    ∃ L : ℝ, Tendsto a atTop (𝓝 L)
end OMA.R_Green87_green_87_variants_exists_tendsto_R1
end
-- STEP Green87.green_87.variants.exists_tendsto.R1.H1
example : OMA.R_Green87_green_87_variants_exists_tendsto_R1.H1 := by
  unfold OMA.R_Green87_green_87_variants_exists_tendsto_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green87.green_87.variants.exists_tendsto.R1.H1
-- STEP Green87.green_87.variants.exists_tendsto.R1.H2
example : OMA.R_Green87_green_87_variants_exists_tendsto_R1.H2 := by
  unfold OMA.R_Green87_green_87_variants_exists_tendsto_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green87.green_87.variants.exists_tendsto.R1.H2
-- END Green87.green_87.variants.exists_tendsto.R1

-- BEGIN Green87.green_87.variants.order.R1
section

/-! Reduction of `Green87.green_87.variants.order` (Eberhard-Ford-Green 2016) to the uniform
upper bound (H1) and uniform lower bound (H2) on `i n k` for `2 <= k` and `2 * k <= n`.
In `main`, we pass to the limit `n -> infinity` via `le_of_tendsto` and `ge_of_tendsto`,
establish nonnegativity of `p k` and the comparison function for `k >= 2`, and deduce
`IsTheta` (`=Θ[atTop]`). -/

namespace OMA.R_Green87_green_87_variants_order_R1

open Filter Asymptotics Topology Green87

/-- Uniform upper bound [EFG16, Theorem 1.1]: there is a constant `C > 0` such that
`i n k <= C * k^(-δ) * (log k)^(-3/2)` for all `k >= 2` and `n >= 2 * k`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, 2 * k ≤ n →
    i n k ≤ C * ((k : ℝ) ^ (-δ) * (Real.log k) ^ (-(3 / 2 : ℝ)))

/-- Uniform lower bound [EFG16, Theorem 1.1]: there is a constant `c > 0` such that
`c * k^(-δ) * (log k)^(-3/2) <= i n k` for all `k >= 2` and `n >= 2 * k`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, 2 * k ≤ n →
    c * ((k : ℝ) ^ (-δ) * (Real.log k) ^ (-(3 / 2 : ℝ))) ≤ i n k
end OMA.R_Green87_green_87_variants_order_R1
end
-- STEP Green87.green_87.variants.order.R1.H1
example : OMA.R_Green87_green_87_variants_order_R1.H1 := by
  unfold OMA.R_Green87_green_87_variants_order_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green87.green_87.variants.order.R1.H1
-- STEP Green87.green_87.variants.order.R1.H2
example : OMA.R_Green87_green_87_variants_order_R1.H2 := by
  unfold OMA.R_Green87_green_87_variants_order_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green87.green_87.variants.order.R1.H2
-- END Green87.green_87.variants.order.R1

-- BEGIN Green87.green_87.variants.order.R2
section

open Filter Asymptotics Green87
open scoped Topology BigOperators

namespace OMA.R_Green87_green_87_variants_order_R2

/-- Proposition 1.3 of Eberhard, Ford and Green. The series divided by k
is the expected number of distinct subset sums for independent Poisson
cycle counts of means 1 through 1/k, divided by k. -/
def H1 : Prop :=
  let mass : ℕ → ℝ := fun k ↦
    (∑' a : Fin k → ℕ,
      ((Finset.univ.image (fun b : (j : Fin k) → Fin (a j + 1) ↦
        ∑ j, (j.val + 1) * (b j).val)).card : ℝ) *
      ∏ j : Fin k, Real.exp (-(1 / ((j.val + 1 : ℕ) : ℝ))) /
        ((a j).factorial * (((j.val + 1 : ℕ) : ℝ) ^ a j))) / (k : ℝ)
  ∃ C c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 2 * k ≤ n →
    ‖i n k‖ ≤ C * ‖mass k‖ ∧ c * ‖mass k‖ ≤ ‖i n k‖

/-- Proposition 1.4 of Eberhard, Ford and Green, normalized by k. -/
def H2 : Prop :=
  let mass : ℕ → ℝ := fun k ↦
    (∑' a : Fin k → ℕ,
      ((Finset.univ.image (fun b : (j : Fin k) → Fin (a j + 1) ↦
        ∑ j, (j.val + 1) * (b j).val)).card : ℝ) *
      ∏ j : Fin k, Real.exp (-(1 / ((j.val + 1 : ℕ) : ℝ))) /
        ((a j).factorial * (((j.val + 1 : ℕ) : ℝ) ^ a j))) / (k : ℝ)
  mass =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-δ) * (1 + Real.log k) ^ (-(3 / 2 : ℝ))

theorem bridge_compare (A : ℕ → ℝ) (r : ℝ) :
    (fun k : ℕ ↦ A k * (1 + Real.log k) ^ r) =Θ[atTop]
      fun k : ℕ ↦ A k * (Real.log k) ^ r := by
  let L : ℕ → ℝ := fun k ↦ Real.log k
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbase : (fun k ↦ 1 + L k) ~[atTop] L :=
    (IsEquivalent.refl (u := L) (l := atTop)).const_add_of_norm_tendsto_atTop (tendsto_norm_atTop_atTop.comp hL)
  have hn : 0 ≤ L := by
    intro k
    cases k with
    | zero => simp [L]
    | succ k => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)
  exact (isTheta_refl A atTop).mul (hbase.rpow hn (r := r)).isTheta
end OMA.R_Green87_green_87_variants_order_R2
end
-- STEP Green87.green_87.variants.order.R2.H1
example : OMA.R_Green87_green_87_variants_order_R2.H1 := by
  unfold OMA.R_Green87_green_87_variants_order_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green87.green_87.variants.order.R2.H1
-- STEP Green87.green_87.variants.order.R2.H2
example : OMA.R_Green87_green_87_variants_order_R2.H2 := by
  unfold OMA.R_Green87_green_87_variants_order_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green87.green_87.variants.order.R2.H2
-- END Green87.green_87.variants.order.R2

-- BEGIN Green87.green_87.variants.order.R2.H2.R1
section
open Filter Asymptotics MeasureTheory Real Finset
open scoped BigOperators
namespace OMA.R_Green87_green_87_variants_order_R2_H2_R1

/-- Lower estimate for the Poisson subset-sum expectation. -/
def H1 : Prop :=
  let mass : ℕ → ℝ := fun k ↦
    (∑' a : Fin k → ℕ,
      ((Finset.univ.image (fun b : (j : Fin k) → Fin (a j + 1) ↦
        ∑ j, (j.val + 1) * (b j).val)).card : ℝ) *
      ∏ j : Fin k, Real.exp (-(1 / ((j.val + 1 : ℕ) : ℝ))) /
        ((a j).factorial * (((j.val + 1 : ℕ) : ℝ) ^ a j))) / (k : ℝ)
  let scale := fun k : ℕ ↦ (k:ℝ)^(-Green87.δ)*(1+Real.log k)^(-(3/2:ℝ))
  scale =O[atTop] mass

/-- Upper comparison with the finite ordered-simplex series at the preceding dyadic size. -/
def H2 : Prop :=
  let mass : ℕ → ℝ := fun k ↦
    (∑' a : Fin k → ℕ,
      ((Finset.univ.image (fun b : (j : Fin k) → Fin (a j + 1) ↦
        ∑ j, (j.val + 1) * (b j).val)).card : ℝ) *
      ∏ j : Fin k, Real.exp (-(1 / ((j.val + 1 : ℕ) : ℝ))) /
        ((a j).factorial * (((j.val + 1 : ℕ) : ℝ) ^ a j))) / (k : ℝ)
  let bound := fun m : ℕ ↦
    let d : ℕ := 2^m
    let u := fun r : ℕ ↦ ∫ x in (Set.Icc (0:Fin r → ℝ) 1 ∩ {x | Monotone x}),
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (r+1) ↦
        (1+∑ i : Fin r with i.val < j.val, (d:ℝ)^(x i))/(2:ℝ)^j.val)
    Real.exp 1 / (((d:ℝ)+1)*d) * ((∑ r ∈ Finset.range (Nat.clog 4 (d^20)),
      (2*(harmonic d:ℝ))^r*u r) + Real.exp 8/(d:ℝ)^12)
  ∀ k : ℕ, 0 < k → mass k ≤ bound (Nat.log 2 k)

/-- Purely geometric dyadic estimate, including the explicit negligible tail. -/
def H3 : Prop :=
  let bound := fun m : ℕ ↦
    let d : ℕ := 2^m
    let u := fun r : ℕ ↦ ∫ x in (Set.Icc (0:Fin r → ℝ) 1 ∩ {x | Monotone x}),
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (r+1) ↦
        (1+∑ i : Fin r with i.val < j.val, (d:ℝ)^(x i))/(2:ℝ)^j.val)
    Real.exp 1 / (((d:ℝ)+1)*d) * ((∑ r ∈ Finset.range (Nat.clog 4 (d^20)),
      (2*(harmonic d:ℝ))^r*u r) + Real.exp 8/(d:ℝ)^12)
  let scale := fun k : ℕ ↦ (k:ℝ)^(-Green87.δ)*(1+Real.log k)^(-(3/2:ℝ))
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, bound m ≤ C * scale (2^m)
end OMA.R_Green87_green_87_variants_order_R2_H2_R1
end
-- STEP Green87.green_87.variants.order.R2.H2.R1.H1
example : OMA.R_Green87_green_87_variants_order_R2_H2_R1.H1 := by
  unfold OMA.R_Green87_green_87_variants_order_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green87.green_87.variants.order.R2.H2.R1.H1
-- END Green87.green_87.variants.order.R2.H2.R1

-- BEGIN Green91.green_91.R1
section

/-! Friendly bisections of G(n, 1/2) with 99 percent friendly vertices, from the theorem of
Ferber, Kwan, Narayanan, Sah and Sawhney, Friendly bisections of random graphs (2022): with
probability tending to 1 there is a bisection in which all but o(n) vertices are friendly.
This is the catalogue's Green91.green_91.variants.fknss. The remaining step is that an o(n)
error is eventually at most n / 100; the passage to the probabilities is monotonicity of the
measure. -/

namespace OMA.R_Green91_green_91_R1
open Filter Asymptotics Topology

/-- The theorem of Ferber, Kwan, Narayanan, Sah and Sawhney. -/
def H1 : Prop := ∃ f : ℕ → ℝ, f =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
  Tendsto (fun n : ℕ ↦ Green91.prob n fun G ↦
    ∃ s : Finset (Fin n), s.card = n / 2 ∧ (n : ℝ) - f n ≤ Green91.numFriendly G s)
    atTop (𝓝 1)

/-- An o(n) error is eventually at most n / 100. -/
def H2 : Prop := ∀ f : ℕ → ℝ, f =o[atTop] (fun n : ℕ ↦ (n : ℝ)) →
  ∀ᶠ n : ℕ in atTop, (99 / 100 : ℝ) * n ≤ (n : ℝ) - f n
end OMA.R_Green91_green_91_R1
end
-- STEP Green91.green_91.R1.H1
example : OMA.R_Green91_green_91_R1.H1 := by
  unfold OMA.R_Green91_green_91_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green91.green_91.R1.H1
-- STEP Green91.green_91.R1.H2
example : OMA.R_Green91_green_91_R1.H2 := by
  unfold OMA.R_Green91_green_91_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green91.green_91.R1.H2
-- END Green91.green_91.R1

-- BEGIN Green91.green_91.R1.H1.R1
section

/-! Diagonal selection of a single deficit from fixed tolerances on the
even and odd graph sizes. No rate of convergence in either input is needed. -/

namespace OMA.R_Green91_green_91_R1_H1_R1

open Filter Asymptotics
open scoped Topology

/-- The fixed-tolerance probability estimate on even graph sizes. -/
def H1 : Prop :=
  ∀ j : ℕ, ∀ᶠ m : ℕ in atTop,
    let n := 2 * m
    ENNReal.ofReal (1 - ((j : ℝ) + 1)⁻¹) ≤ Green91.prob n fun G ↦
      ∃ s : Finset (Fin n), s.card = n / 2 ∧
        (n : ℝ) - (n : ℝ) * ((j : ℝ) + 1)⁻¹ ≤ Green91.numFriendly G s

/-- The fixed-tolerance probability estimate on odd graph sizes. -/
def H2 : Prop :=
  ∀ j : ℕ, ∀ᶠ m : ℕ in atTop,
    let n := 2 * m + 1
    ENNReal.ofReal (1 - ((j : ℝ) + 1)⁻¹) ≤ Green91.prob n fun G ↦
      ∃ s : Finset (Fin n), s.card = n / 2 ∧
        (n : ℝ) - (n : ℝ) * ((j : ℝ) + 1)⁻¹ ≤ Green91.numFriendly G s
end OMA.R_Green91_green_91_R1_H1_R1
end
-- STEP Green91.green_91.R1.H1.R1.H1
example : OMA.R_Green91_green_91_R1_H1_R1.H1 := by
  unfold OMA.R_Green91_green_91_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green91.green_91.R1.H1.R1.H1
-- STEP Green91.green_91.R1.H1.R1.H2
example : OMA.R_Green91_green_91_R1_H1_R1.H2 := by
  unfold OMA.R_Green91_green_91_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green91.green_91.R1.H1.R1.H2
-- END Green91.green_91.R1.H1.R1

-- BEGIN Green91.green_91.variants.all_friendly.R1
section

/-! The even-size positive-margin result implies the exact all-size
formulation. A chosen last vertex can be deleted after putting it in the
first half. The remaining margins decrease by at most one. -/

namespace OMA.R_Green91_green_91_variants_all_friendly_R1

open Green91 Finset Filter MeasureTheory Topology
open scoped Classical

private theorem filter_drop_last (n : ℕ) (P : Fin (n + 1) → Prop)
    [DecidablePred P] :
    (univ.filter (fun x : Fin n ↦ P x.castSucc)).map Fin.castSuccEmb =
      (univ.filter P).erase (Fin.last n) := by
  classical
  ext y
  induction y using Fin.lastCases with
  | last => simp [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last]
  | cast y => simp [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last]

private theorem filter_counts (n : ℕ) (P : Fin (n + 1) → Prop)
    [DecidablePred P] :
    (univ.filter (fun x : Fin n ↦ P x.castSucc)).card ≤ (univ.filter P).card ∧
    (univ.filter P).card ≤ (univ.filter (fun x : Fin n ↦ P x.castSucc)).card + 1 := by
  classical
  have h : (univ.filter (fun x : Fin n ↦ P x.castSucc)).card =
      ((univ.filter P).erase (Fin.last n)).card := by
    rw [← filter_drop_last n P, card_map]
  rw [h]
  refine ⟨card_erase_le, ?_⟩
  by_cases hmem : Fin.last n ∈ univ.filter P
  · have hpos : 0 < (univ.filter P).card := card_pos.mpr ⟨_, hmem⟩
    rw [card_erase_of_mem hmem]
    omega
  · rw [erase_eq_of_notMem hmem]
    omega

private theorem friendliness_complement {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Finset (Fin n)) (v : Fin n) : friendliness G sᶜ v = friendliness G s v := by
  classical
  have same (w : Fin n) : ((w ∈ sᶜ ↔ v ∈ sᶜ) ↔ (w ∈ s ↔ v ∈ s)) := by
    simp only [mem_compl]
    tauto
  simp only [friendliness, same]

private theorem delete_friendly {n m : ℕ} (hn : 2 * m = n + 1)
    (G : SimpleGraph (Fin (n + 1))) (s : Finset (Fin (n + 1))) (hs : s.card = m)
    (hf : ∀ v, 2 ≤ friendliness G s v) :
    ∃ t : Finset (Fin n), t.card = n / 2 ∧
      ∀ v, 0 < friendliness (G.comap Fin.castSucc) t v := by
  classical
  have orient : ∃ t : Finset (Fin (n + 1)), t.card = m ∧ Fin.last n ∈ t ∧
      ∀ v, 2 ≤ friendliness G t v := by
    by_cases hl : Fin.last n ∈ s
    · exact ⟨s, hs, hl, hf⟩
    · refine ⟨sᶜ, ?_, mem_compl.mpr hl, fun v ↦ ?_⟩
      · rw [Finset.card_compl, Fintype.card_fin, hs]
        omega
      · rw [friendliness_complement]
        exact hf v
  obtain ⟨s₀, hs₀, hl, hs₀f⟩ := orient
  let t := univ.filter (fun x : Fin n ↦ x.castSucc ∈ s₀)
  have t_mem (x : Fin n) : x ∈ t ↔ x.castSucc ∈ s₀ := by simp [t]
  refine ⟨t, ?_, ?_⟩
  · have hfull : univ.filter (fun x ↦ x ∈ s₀) = s₀ := by ext x; simp
    have hsmall : univ.filter (fun x : Fin n ↦ x.castSucc ∈ s₀) = t := by
      ext x
      simp [t_mem]
    have hmap := filter_drop_last n (fun x ↦ x ∈ s₀)
    rw [hsmall, hfull] at hmap
    calc
      t.card = (t.map Fin.castSuccEmb).card := (card_map _).symm
      _ = n / 2 := by rw [hmap, card_erase_of_mem hl, hs₀]; omega
  · intro v
    let own (w : Fin (n + 1)) := G.Adj v.castSucc w ∧ (w ∈ s₀ ↔ v.castSucc ∈ s₀)
    let other (w : Fin (n + 1)) := G.Adj v.castSucc w ∧ ¬ (w ∈ s₀ ↔ v.castSucc ∈ s₀)
    have cntOwn : ((univ.filter own).card : ℤ) ≤
        (univ.filter (fun x : Fin n ↦ own x.castSucc)).card + 1 := by
      exact_mod_cast (filter_counts n own).2
    have cntOther : ((univ.filter (fun x : Fin n ↦ other x.castSucc)).card : ℤ) ≤
        (univ.filter other).card := by
      exact_mod_cast (filter_counts n other).1
    have eqOld : friendliness G s₀ v.castSucc =
        ((univ.filter own).card : ℤ) - (univ.filter other).card := by
      unfold friendliness
      apply congrArg₂ (· - ·) <;>
        apply congrArg (fun A : Finset (Fin (n + 1)) ↦ (A.card : ℤ)) <;>
        ext w <;> simp [own, other]
    have eqNew : friendliness (G.comap Fin.castSucc) t v =
        ((univ.filter (fun x : Fin n ↦ own x.castSucc)).card : ℤ) -
          (univ.filter (fun x : Fin n ↦ other x.castSucc)).card := by
      unfold friendliness
      apply congrArg₂ (· - ·) <;>
        apply congrArg (fun A : Finset (Fin n) ↦ (A.card : ℤ)) <;>
        ext w <;> simp [own, other, t_mem]
    have old : 2 ≤ ((univ.filter own).card : ℤ) - (univ.filter other).card := by
      rw [← eqOld]
      exact hs₀f v.castSucc
    rw [eqNew]
    linarith only [cntOwn, cntOther, old]

private theorem prob_mono {n : ℕ} {P Q : SimpleGraph (Fin n) → Prop}
    (h : ∀ G, P G → Q G) : prob n P ≤ prob n Q :=
  measure_mono fun G hG ↦ h G hG

/-- The even-size random graph has a bisection whose smallest margin is
at least two, with probability tending to one. -/
def H1 : Prop :=
  Tendsto (fun m : ℕ ↦ prob (2 * m) fun G ↦
    ∃ s : Finset (Fin (2 * m)), s.card = m ∧ ∀ v, 2 ≤ friendliness G s v)
    atTop (𝓝 1)

/-- Deleting a fixed vertex preserves the binomial random graph law on
the remaining labeled vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (P : SimpleGraph (Fin n) → Prop),
    prob (n + 1) (fun G ↦ P (G.comap Fin.castSucc)) = prob n P
end OMA.R_Green91_green_91_variants_all_friendly_R1
end
-- STEP Green91.green_91.variants.all_friendly.R1.H2
example : OMA.R_Green91_green_91_variants_all_friendly_R1.H2 := by
  unfold OMA.R_Green91_green_91_variants_all_friendly_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green91.green_91.variants.all_friendly.R1.H2
-- END Green91.green_91.variants.all_friendly.R1

-- BEGIN Green91.green_91.variants.fknss.R1
section

-- Credit: @marcusbuffett
namespace OMA.R_Green91_green_91_variants_fknss_R1
open Green91 Filter Asymptotics
open scoped Topology

/-- The fixed-error probabilistic estimate for friendly bisections. -/
def H1 : Prop :=
  ∀ k : ℕ, Tendsto (fun n : ℕ ↦ prob n fun G ↦
    ∃ s : Finset (Fin n), s.card = n / 2 ∧
      (n : ℝ) - (1 / ((k : ℝ) + 1)) * n ≤ numFriendly G s) atTop (𝓝 1)

/-- Select a diverging accuracy index while preserving convergence in probability values. -/
def H2 : Prop :=
  ∀ P : ℕ → ℕ → ENNReal, (∀ k, Tendsto (P k) atTop (𝓝 1)) →
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (fun n ↦ P (k n) n) atTop (𝓝 1)
end OMA.R_Green91_green_91_variants_fknss_R1
end
-- STEP Green91.green_91.variants.fknss.R1.H1
example : OMA.R_Green91_green_91_variants_fknss_R1.H1 := by
  unfold OMA.R_Green91_green_91_variants_fknss_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green91.green_91.variants.fknss.R1.H1
-- STEP Green91.green_91.variants.fknss.R1.H2
example : OMA.R_Green91_green_91_variants_fknss_R1.H2 := by
  unfold OMA.R_Green91_green_91_variants_fknss_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green91.green_91.variants.fknss.R1.H2
-- END Green91.green_91.variants.fknss.R1

-- BEGIN Green92.green_92.variants.chase_lower.R1
section

-- Credit: @marcusbuffett
namespace OMA.R_Green92_green_92_variants_chase_lower_R1
open Filter Finset Green92
open scoped Classical

/-- Chase's binary testing lower bound for two competing source strings. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, n % 4 = 3 →
    ∃ x y : Fin n → Bool, x ≠ y ∧
      ∀ (m : ℕ) (D : (Fin m → List Bool) → Prop),
      (9/10 : ℝ) ≤ ((univ.filter fun S : Fin m → Finset (Fin n) =>
        D (fun j => Green92.trace x (S j))).card : ℝ) / Fintype.card (Fin m → Finset (Fin n)) →
      (9/10 : ℝ) ≤ ((univ.filter fun S : Fin m → Finset (Fin n) =>
        ¬ D (fun j => Green92.trace y (S j))).card : ℝ) / Fintype.card (Fin m → Finset (Fin n)) →
      c * (n : ℝ)^(3/2 : ℝ) / Real.log n ^ 7 ≤ m

/-- A finite number of independent traces suffices, since a trace can retain every bit. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∃ R : (Fin m → List Bool) → Fin n → Bool,
    ∀ x, (9/10 : ℝ) ≤ successProb R x
end OMA.R_Green92_green_92_variants_chase_lower_R1
end
-- STEP Green92.green_92.variants.chase_lower.R1.H1
example : OMA.R_Green92_green_92_variants_chase_lower_R1.H1 := by
  unfold OMA.R_Green92_green_92_variants_chase_lower_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green92.green_92.variants.chase_lower.R1.H1
-- STEP Green92.green_92.variants.chase_lower.R1.H2
example : OMA.R_Green92_green_92_variants_chase_lower_R1.H2 := by
  unfold OMA.R_Green92_green_92_variants_chase_lower_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green92.green_92.variants.chase_lower.R1.H2
-- END Green92.green_92.variants.chase_lower.R1

-- ANC R Green92.green_92.variants.chase_lower.R1.H1.R1
section

/-! Chase's lower bound at deletion probability one half. The two inputs
are single-trace estimates for the explicit pair of defect strings:
concentration of the length and number of contiguous 01 pairs, and the
quadratic discrepancy on the typical set. We derive the many-sample
testing inequality by tensorizing the Hellinger affinity. -/
namespace OMA.R_Green92_green_92_variants_chase_lower_R1_H1_R1
open Finset Real Filter
open scoped Classical

private lemma joint {α β:Type} [Fintype α] [Fintype β] [DecidableEq β] (m:ℕ)
    (f:α→β) (T:Finset (Fin m→β)) :
    ((univ.filter (fun a:Fin m→α => (fun j => f (a j))∈T)).card:ℝ)/Fintype.card (Fin m→α) =
    ∑ w∈T,∏ j,(((univ.filter (fun a => f a=w j)).card:ℝ)/Fintype.card α) := by
  classical
  have ff (w:Fin m→β) : univ.filter (fun a:Fin m→α => (fun j => f (a j))=w) =
      Fintype.piFinset (fun j => univ.filter (fun a => f a=w j)) := by
    ext a; simp [funext_iff]
  have h := sum_card_fiberwise_eq_card_filter (univ:Finset (Fin m→α)) T (fun a j => f (a j))
  simp_rw [ff,Fintype.card_piFinset] at h
  rw [←h,Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro w _
  rw [Nat.cast_prod,Finset.prod_div_distrib]
  simp

private lemma total {α β:Type} [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β] (f:α→β) :
    (∑ w:β,(((univ.filter (fun a => f a=w)).card:ℝ)/Fintype.card α))=1 := by
  classical
  have e := sum_card_fiberwise_eq_card_filter (univ:Finset α) (univ:Finset β) f
  rw [←Finset.sum_div,←Nat.cast_sum,e]
  simp

private lemma independent {β:Type} [Fintype β] (m:ℕ) (F:β→ℝ) :
    ∑ w:Fin m→β,∏ j,F (w j)=(∑ u,F u)^m := by
  classical
  simpa using (sum_pow' (univ:Finset β) F m).symm

private lemma testing {α β:Type} [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β]
    (f g:α→β) (m:ℕ) (T:Finset (Fin m→β))
    (successF:(9/10:ℝ)≤((univ.filter (fun a:Fin m→α => (fun j => f (a j))∈T)).card:ℝ)/Fintype.card (Fin m→α))
    (successG:(9/10:ℝ)≤((univ.filter (fun a:Fin m→α => (fun j => g (a j))∈Tᶜ)).card:ℝ)/Fintype.card (Fin m→α)) :
    let P := fun w => ((univ.filter (fun a => f a=w)).card:ℝ)/Fintype.card α
    let Q := fun w => ((univ.filter (fun a => g a=w)).card:ℝ)/Fintype.card α
    1/3 ≤ (m:ℝ)* ∑ w:β,(sqrt (P w)-sqrt (Q w))^2 := by
  classical
  intro P Q
  let U (w:Fin m→β) := ∏ j,P (w j)
  let V (w:Fin m→β) := ∏ j,Q (w j)
  let a := ∑ w:β,sqrt (P w)*sqrt (Q w)
  have p0 (w) : 0≤ P w := by dsimp [P];positivity
  have q0 (w) : 0≤ Q w := by dsimp [Q];positivity
  have u0 (w) : 0≤ U w := prod_nonneg fun j _ => p0 _
  have v0 (w) : 0≤ V w := prod_nonneg fun j _ => q0 _
  have sp : ∑ w,P w=1 := total f
  have sq : ∑ w,Q w=1 := total g
  have a0 : 0≤ a := sum_nonneg (fun _ _ => by positivity)
  have a1 : a≤1 := by
    have e := sum_sqrt_mul_sqrt_le (univ:Finset β) p0 q0
    simpa [a,sp,sq] using e
  have su : ∑ w,U w=1 := by simpa [U,sp] using independent m P
  have sv : ∑ w,V w=1 := by simpa [V,sq] using independent m Q
  have tu := Finset.sum_add_sum_compl T U
  have tv := Finset.sum_add_sum_compl T V
  rw [joint] at successF successG
  change 9/10≤∑ w∈T,U w at successF
  change 9/10≤∑ w∈Tᶜ,V w at successG
  have ut := sum_nonneg (s:=T) (fun w _ => u0 w)
  have uc := sum_nonneg (s:=Tᶜ) (fun w _ => u0 w)
  have vt := sum_nonneg (s:=T) (fun w _ => v0 w)
  have vc := sum_nonneg (s:=Tᶜ) (fun w _ => v0 w)
  have cut (L:Finset (Fin m→β)) (X Y:(Fin m→β)→ℝ) (x0:∀ w,0≤ X w) (y0:∀ w,0≤ Y w)
      (xl:∑ w∈L,X w≤1) (yl:∑ w∈L,Y w≤1/10) :
      ∑ w∈L,sqrt (X w)*sqrt (Y w)≤1/3 := by
    refine (sum_sqrt_mul_sqrt_le L x0 y0).trans ?_
    have xx : sqrt (∑ w∈L,X w)≤1 := by simpa using sqrt_le_sqrt xl
    have yy : sqrt (∑ w∈L,Y w)≤1/3 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
    simpa using mul_le_mul xx yy (sqrt_nonneg _) zero_le_one
  have left := cut T U V u0 v0 (by linarith only [tu,su,uc]) (by linarith only [tv,sv,successG])
  have right := cut Tᶜ V U v0 u0 (by linarith only [tv,sv,vt]) (by linarith only [tu,su,successF])
  have tensor : (∑ w:Fin m→β,sqrt (U w)*sqrt (V w))=a^m := by
    rw [←independent m (fun w => sqrt (P w)*sqrt (Q w))]
    apply sum_congr rfl
    intro w _
    rw [Finset.prod_mul_distrib,Real.sqrt_prod univ (fun j _ => p0 _),Real.sqrt_prod univ (fun j _ => q0 _)]
  have split := sum_add_sum_compl T (fun w => sqrt (U w)*sqrt (V w))
  simp_rw [mul_comm (sqrt (V _)) (sqrt (U _))] at right
  have slack : 1/3≤1-a^m := by linarith only [split,tensor,left,right]
  have bern : ∀ j:ℕ, 1-a^j≤(j:ℝ)*(1-a) := by
    intro j;induction j with
    | zero => simp
    | succ j ih =>
      have b := pow_le_one₀ a0 a1 (n:=j)
      rw [pow_succ,Nat.cast_succ]
      nlinarith only [ih,mul_le_mul_of_nonneg_right b (sub_nonneg.mpr a1)]
  have eq : ∑ w:β,(sqrt (P w)-sqrt (Q w))^2=2*(1-a) := by
    calc _ = ∑ w:β,(P w+Q w-2*(sqrt (P w)*sqrt (Q w))) := by
           apply sum_congr rfl;intro w _;nlinarith only [sq_sqrt (p0 w),sq_sqrt (q0 w)]
         _ = _ := by rw [sum_sub_distrib,sum_add_distrib,←mul_sum,sp,sq];dsimp [a];ring
  rw [eq]
  nlinarith only [slack,bern m,mul_nonneg (Nat.cast_nonneg m (α:=ℝ)) (sub_nonneg.mpr a1)]

-- Concentration of the trace length and the number of contiguous 01 pairs.
def H1 : Prop := ∃ C:ℝ, 0< C ∧ ∀ᶠ n:ℕ in atTop,n%4=3 →
  let k := n/4
  let W (b:ℕ) (i:Fin n) : Bool := decide (i.val%2=if i.val<2*b then 1 else 0)
  let p (b:ℕ) (w:List Bool) := ((univ.filter (fun S:Finset (Fin n) => Green92.trace (W b) S=w)).card:ℝ)/Fintype.card (Finset (Fin n))
  let T := univ.image (Green92.trace (W k)) ∪ univ.image (Green92.trace (W (k+1)))
  let E (w:List Bool) := |(w.length:ℝ)-2*k|≤ sqrt k*log k ∧
    |(((w.zip w.tail).count (false,true):ℕ):ℝ)-2*k/3|≤ sqrt k*log k
  ∑ w∈T.filter (fun w => ¬E w),(p k w+p (k+1) w) ≤ C*(log n)^7/(n:ℝ)^(3/2:ℝ)

-- Chase's single-trace quadratic discrepancy estimate on the typical set.
def H2 : Prop := ∃ C:ℝ, 0< C ∧ ∀ᶠ n:ℕ in atTop,n%4=3 →
  let k := n/4
  let W (b:ℕ) (i:Fin n) : Bool := decide (i.val%2=if i.val<2*b then 1 else 0)
  let p (b:ℕ) (w:List Bool) := ((univ.filter (fun S:Finset (Fin n) => Green92.trace (W b) S=w)).card:ℝ)/Fintype.card (Finset (Fin n))
  let T := univ.image (Green92.trace (W k)) ∪ univ.image (Green92.trace (W (k+1)))
  let E (w:List Bool) := |(w.length:ℝ)-2*k|≤ sqrt k*log k ∧
    |(((w.zip w.tail).count (false,true):ℕ):ℝ)-2*k/3|≤ sqrt k*log k
  ∑ w∈T.filter E,(sqrt (p k w)-sqrt (p (k+1) w))^2 ≤ C*(log n)^7/(n:ℝ)^(3/2:ℝ)
end OMA.R_Green92_green_92_variants_chase_lower_R1_H1_R1
end

-- BEGIN Green92.green_92.variants.chase_lower.R1.H1.R1.H2.R1
section

/-! The deletion masks of the defect strings split according to whether they retain
the extra one. Embeddings in a run of alternating pairs are counted by a single
binomial coefficient. The remaining analytic estimate is the weighted second moment
of the difference of the two binomial sums in Chase, Section 3. -/
namespace OMA.R_Green92_green_92_variants_chase_lower_R1_H1_R1_H2_R1
open Finset Real Filter

private theorem distance (b u v n:ℕ) :
    (sqrt (((b+u:ℕ):ℝ)/(2:ℝ)^n)-sqrt (((b+v:ℕ):ℝ)/(2:ℝ)^n))^2 ≤
      ((u:ℝ)-v)^2/((2:ℝ)^n*(max 1 b:ℕ)) := by
  let s := sqrt (((b+u:ℕ):ℝ)/(2:ℝ)^n)
  let t := sqrt (((b+v:ℕ):ℝ)/(2:ℝ)^n)
  have h : 0<(2:ℝ)^n := by positivity
  have es : s^2=((b+u:ℕ):ℝ)/(2:ℝ)^n := sq_sqrt (by positivity)
  have et : t^2=((b+v:ℕ):ℝ)/(2:ℝ)^n := sq_sqrt (by positivity)
  have st : 0 ≤ s*t := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  change (s-t)^2≤_
  by_cases empty : b+u=0 ∧ b+v=0
  · obtain ⟨rfl,rfl,rfl⟩ : b=0 ∧ u=0 ∧ v=0 := by omega
    simp [s,t]
  have hi : max 1 b ≤ (b+u)+(b+v) := by omega
  have z : ((max 1 b:ℕ):ℝ)/(2:ℝ)^n ≤ (s+t)^2 := by
    have hr : (((max 1 b:ℕ):ℝ))/(2:ℝ)^n ≤ (((b+u)+(b+v):ℕ):ℝ)/(2:ℝ)^n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hi) h.le
    rw [Nat.cast_add,add_div] at hr
    nlinarith only [es,et,hr,st]
  have eq : (s-t)*(s+t)=((u:ℝ)-v)/(2:ℝ)^n := by
    calc _ = s^2-t^2 := by ring
         _ = _ := by rw [es,et,←sub_div]; push_cast; ring
  have hh := mul_le_mul_of_nonneg_left z (sq_nonneg (s-t))
  rw [←mul_pow,eq,div_pow] at hh
  have pos : (0:ℝ)<(max 1 b:ℕ) := by exact_mod_cast (by omega : 0 < max 1 b)
  apply (le_div_iff₀ (mul_pos h pos)).mpr
  calc _ = ((s-t)^2 * (((max 1 b:ℕ):ℝ)/(2:ℝ)^n))*((2:ℝ)^n)^2 := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg ((2:ℝ)^n))
       _ = _ := by field_simp

def H1 : Prop := ∀ n : ℕ, n%4=3 →
  let k := n/4
  let W (b:ℕ) (i:Fin n) : Bool := decide (i.val%2=if i.val<2*b then 1 else 0)
  let F (a:ℕ) (v:List Bool) := (a+(v.zip v.tail).count (false,true)).choose v.length
  let B (w:List Bool) := F (2*k+1) w
  let D (b:ℕ) (w:List Bool) := ∑ j∈range w.length,if w[j]?=some true then
    F b (w.take j)*F (2*k+1-b) (w.drop (j+1)) else 0
  ∀ b, b≤2*k+1 → ∀ w:List Bool,
    (univ.filter (fun S:Finset (Fin n) => Green92.trace (W b) S=w)).card=B w+D b w

def H2 : Prop := ∃ C:ℝ, 0<C ∧ ∀ᶠ n:ℕ in atTop,n%4=3 →
  let k := n/4
  let F (a:ℕ) (v:List Bool) := (a+(v.zip v.tail).count (false,true)).choose v.length
  let B (w:List Bool) := F (2*k+1) w
  let D (b:ℕ) (w:List Bool) := ∑ j∈range w.length,if w[j]?=some true then
    F b (w.take j)*F (2*k+1-b) (w.drop (j+1)) else 0
  let U := (range (n+1)).biUnion fun m => (univ : Finset (Fin m→Bool)).image List.ofFn
  let E (w:List Bool) := |(w.length:ℝ)-2*k|≤ sqrt k*log k ∧
    |(((w.zip w.tail).count (false,true):ℕ):ℝ)-2*k/3|≤ sqrt k*log k
  ∑ w∈U.filter E, ((D k w:ℝ)-D (k+1) w)^2 / ((2:ℝ)^n * (max 1 (B w):ℕ)) ≤
    C*(log n)^7/(n:ℝ)^(3/2:ℝ)
end OMA.R_Green92_green_92_variants_chase_lower_R1_H1_R1_H2_R1
end
-- STEP Green92.green_92.variants.chase_lower.R1.H1.R1.H2.R1.H1
example : OMA.R_Green92_green_92_variants_chase_lower_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Green92_green_92_variants_chase_lower_R1_H1_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green92.green_92.variants.chase_lower.R1.H1.R1.H2.R1.H1
-- END Green92.green_92.variants.chase_lower.R1.H1.R1.H2.R1

-- BEGIN Green92.green_92.variants.chase_upper.R1
section

-- Credit: @marcusbuffett
namespace OMA.R_Green92_green_92_variants_chase_upper_R1
open Finset Filter Green92
open scoped Classical

/-- Amplified pairwise tests at Chase's sample complexity. -/
def H1 : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    let m := ⌈Real.exp (C * (n:ℝ)^(1/5 : ℝ) * Real.log n ^ 5)⌉₊
    ∃ D : (Fin n → Bool) → (Fin n → Bool) → (Fin m → List Bool) → Prop,
      (∀ x y o, x ≠ y → D x y o → ¬ D y x o) ∧ (∀ x y, x ≠ y →
      (univ.filter fun S : Fin m → Finset (Fin n) =>
        ¬ D x y (fun j => Green92.trace x (S j))).card ≤
        Fintype.card (Fin m → Finset (Fin n)) / (10 * 2^n))

/-- A candidate winning every pairwise test gives a decoder, by a union bound. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (D : (Fin n → Bool) → (Fin n → Bool) → (Fin m → List Bool) → Prop),
    (∀ x y o, x ≠ y → D x y o → ¬ D y x o) → (∀ x y, x ≠ y →
      (univ.filter fun S : Fin m → Finset (Fin n) =>
        ¬ D x y (fun j => Green92.trace x (S j))).card ≤
        Fintype.card (Fin m → Finset (Fin n)) / (10 * 2^n)) →
    ∃ R : (Fin m → List Bool) → Fin n → Bool, ∀ x, (9/10 : ℝ) ≤ successProb R x
end OMA.R_Green92_green_92_variants_chase_upper_R1
end
-- STEP Green92.green_92.variants.chase_upper.R1.H1
example : OMA.R_Green92_green_92_variants_chase_upper_R1.H1 := by
  unfold OMA.R_Green92_green_92_variants_chase_upper_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green92.green_92.variants.chase_upper.R1.H1
-- STEP Green92.green_92.variants.chase_upper.R1.H2
example : OMA.R_Green92_green_92_variants_chase_upper_R1.H2 := by
  unfold OMA.R_Green92_green_92_variants_chase_upper_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green92.green_92.variants.chase_upper.R1.H2
-- END Green92.green_92.variants.chase_upper.R1

-- BEGIN Green92.green_92.variants.chase_upper.R1.H1.R1
section

/-!
# Amplification of the one-trace separation in Chase's upper bound

Chase, New upper bounds for trace reconstruction, Section 4,
https://arxiv.org/abs/2009.03296, separates a one-trace statistic from the
concentration of its repeated observations. This reduction proves the scale
conversion and gives a consistent orientation for all pairwise decisions.
-/

namespace OMA.R_Green92_green_92_variants_chase_upper_R1_H1_R1

open Filter Finset Green92
open scoped Topology Classical

private theorem exponent_budget {C n f : ℝ} (hn : 24 ≤ n)
    (hf : Real.log n ≤ f) {m : ℕ}
    (hm : Real.exp ((2*C+2)*f) ≤ (m : ℝ)) :
    Real.exp (-(m : ℝ)*(Real.exp (-C*f))^2/8) * (10 * Real.exp (n * Real.log 2)) ≤ 1 := by
  have hn0 : 0 < n := by linarith
  have hs : Real.exp ((2*C+2)*f) * (Real.exp (-C*f))^2 = Real.exp (2*f) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have ht : n^2 ≤ (m : ℝ) * (Real.exp (-C*f))^2 := calc
    n^2 = Real.exp (2 * Real.log n) := by rw [two_mul, Real.exp_add, Real.exp_log hn0, pow_two]
    _ ≤ Real.exp (2*f) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := hs ▸ mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  have hlogs : Real.log 10 + n * Real.log 2 ≤ n^2/8 := by
    have h10 : Real.log 10 ≤ 10 := Real.log_le_self (by norm_num)
    have h2 : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
    have h2n := mul_le_mul_of_nonneg_left h2 hn0.le
    nlinarith [sq_nonneg (n-24)]
  have harg : -(m : ℝ)*(Real.exp (-C*f))^2/8 ≤ -(Real.log 10 + n*Real.log 2) := by
    linarith
  calc
    _ ≤ Real.exp (-(Real.log 10 + n*Real.log 2)) * (10 * Real.exp (n * Real.log 2)) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) (by positivity)
    _ = 1 := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
      exact inv_mul_cancel₀ (by positivity)

private theorem card_budget {a b d : ℕ} {s : ℝ} (hd : 0 < d)
    (ha : (a : ℝ) ≤ b * s) (hs : s * d ≤ 1) : a ≤ b / d := by
  apply (Nat.le_div_iff_mul_le hd).2
  have hh : (a : ℝ)*d ≤ b := calc
    _ ≤ ((b : ℝ)*s)*d := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
    _ = (b : ℝ)*(s*d) := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  exact_mod_cast hh

/-- The quantitative separation of one trace by a normalized real statistic. -/
def H1 : Prop := ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    let a := Real.exp (-C * ((n : ℝ)^(1/5 : ℝ) * Real.log n ^ 5))
    ∀ x y : Fin n → Bool, x ≠ y → ∃ F : List Bool → ℝ,
      (∀ w, 0 ≤ F w ∧ F w ≤ 1) ∧
      a * Fintype.card (Finset (Fin n)) ≤
        (∑ S : Finset (Fin n), F (trace x S)) - ∑ S : Finset (Fin n), F (trace y S)

/-- Finite concentration of bounded independent observations distinguishes two means. -/
def H2 : Prop := ∀ (n m : ℕ) (x y : Fin n → Bool) (F : List Bool → ℝ) (a : ℝ),
    0 < m → 0 < a → a ≤ 1 → (∀ w, 0 ≤ F w ∧ F w ≤ 1) →
    a * Fintype.card (Finset (Fin n)) ≤
      (∑ S : Finset (Fin n), F (trace x S)) - ∑ S : Finset (Fin n), F (trace y S) →
    ∃ T : (Fin m → List Bool) → Prop,
      let b := (Fintype.card (Fin m → Finset (Fin n)) : ℝ) * Real.exp (-(m:ℝ)*a^2/8)
      ((univ.filter fun S : Fin m → Finset (Fin n) => ¬T (fun i => trace x (S i))).card : ℝ) ≤ b ∧
      ((univ.filter fun S : Fin m → Finset (Fin n) => T (fun i => trace y (S i))).card : ℝ) ≤ b
end OMA.R_Green92_green_92_variants_chase_upper_R1_H1_R1
end
-- STEP Green92.green_92.variants.chase_upper.R1.H1.R1.H2
example : OMA.R_Green92_green_92_variants_chase_upper_R1_H1_R1.H2 := by
  unfold OMA.R_Green92_green_92_variants_chase_upper_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green92.green_92.variants.chase_upper.R1.H1.R1.H2
-- END Green92.green_92.variants.chase_upper.R1.H1.R1

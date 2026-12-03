import Mathlib
import FormalConjectures.ErdosProblems.«500»
import FormalConjectures.ErdosProblems.«507»
import FormalConjectures.ErdosProblems.«509»
import FormalConjectures.ErdosProblems.«50»
import FormalConjectures.ErdosProblems.«525»
import FormalConjectures.ErdosProblems.«535»
import FormalConjectures.ErdosProblems.«542»
import FormalConjectures.ErdosProblems.«545»
import FormalConjectures.ErdosProblems.«551»
import FormalConjectures.ErdosProblems.«5»
set_option maxHeartbeats 40000

-- ANC R Erdos5.erdos_5.variants.merikoski_measure.R1
section

-- Credit: @marcusbuffett
namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1

open Filter MeasureTheory Real Set Erdos5
open scoped Topology

-- Merikoski's four-shift sieve theorem, in its original prime normalization.
def H1 : Prop := ∀ β : Fin 4 → ℝ, Monotone β →
    ∃ i j, i < j ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun k => (primeGap (n k) : ℝ) / log (Nat.nth Nat.Prime (n k)))
        atTop (𝓝 (β j - β i))

-- Passing from prime normalization to index normalization.
def H2 : Prop := Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n) / log n) atTop (𝓝 1)

-- Choose a point near the left end of the remaining set. Its forbidden
-- successors cost at most one translated copy of the difference set and ε.
private lemma selectPoint {T ε : ℝ} {S A : Set ℝ} (he : 0 < ε)
    (ha : A ⊆ Icc 0 T) (hp : 0 < volume.real A) :
    ∃ x ∈ A, ∃ B ⊆ A, (∀ y ∈ B, x < y ∧ y-x ∉ S) ∧
      volume.real A - ε - volume.real (S ∩ Icc 0 T) ≤ volume.real B := by
  have hn : A.Nonempty := by
    by_contra! h
    simp [h] at hp
  have hb : BddBelow A := ⟨0, fun y hy => (ha hy).1⟩
  obtain ⟨x,hx,hsmall⟩ := exists_lt_of_csInf_lt hn (show sInf A < sInf A + ε by linarith)
  let I := Icc (sInf A) x
  let D := (fun y : ℝ => y + -x) ⁻¹' (S ∩ Icc 0 T)
  let B := (A \ I) \ D
  have hμ : volume D = volume (S ∩ Icc 0 T) := measure_preimage_add_right _ _ _
  have hD : volume D ≠ ⊤ := hμ ▸ measure_ne_top_of_subset inter_subset_right (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hI : volume I ≠ ⊤ := by dsimp [I]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hi : volume.real I ≤ ε := by
    rw [Real.volume_real_Icc_of_le (csInf_le hb hx)]
    linarith
  refine ⟨x,hx,B,fun _ hy => hy.1.1,?_,?_⟩
  · intro y hy
    obtain ⟨⟨hya,hyi⟩,hyd⟩ := hy
    have hxy : x < y := lt_of_not_ge fun h => hyi ⟨csInf_le hb hya,h⟩
    refine ⟨hxy,fun hs => hyd ?_⟩
    change y + -x ∈ S ∩ Icc 0 T
    rw [← sub_eq_add_neg]
    exact ⟨hs,sub_nonneg.mpr hxy.le,by linarith [(ha hx).1,(ha hya).2]⟩
  · have h₁ := le_measureReal_sdiff (s₁ := A) hI
    have h₂ := le_measureReal_sdiff (s₁ := A \ I) hD
    have hr : volume.real D = volume.real (S ∩ Icc 0 T) := congrArg ENNReal.toReal hμ
    dsimp [B]
    linarith
end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1
end

-- BEGIN Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1
section

-- Reduction Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1 of step
-- Erdos5.erdos_5.variants.merikoski_measure.R1.H1
-- Credit: @arindale
--
-- The step is Merikoski's four-shift theorem in the prime normalization
-- `primeGap n / log (p_n)`.  We reduce it to the same theorem in the index
-- normalization used by `limitPointSet` (where `normalizedGap n` divides by
-- `log n`), plus the elementary transfer of a limit point between the two
-- normalizations, which only uses `log (p_n) / log n -> 1`.

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1

open Filter MeasureTheory Real Set Erdos5
open scoped Topology

/-- Merikoski's four-shift theorem, in the index normalization of `limitPointSet`:
for any monotone four-tuple, some difference is a limit point of the normalized
prime gaps. -/
def H1 : Prop :=
  ∀ β : Fin 4 → ℝ, Monotone β → ∃ i j, i < j ∧ β j - β i ∈ limitPointSet

/-- Transfer of a limit point from the index normalization to the prime
normalization `primeGap n / log (p_n)`. -/
def H2 : Prop :=
  ∀ x : ℝ, x ∈ limitPointSet →
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun k => (primeGap (n k) : ℝ) / log (Nat.nth Nat.Prime (n k)))
        atTop (𝓝 x)
end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1
end
-- STEP Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H2
example : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H2
-- END Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1

-- BEGIN Erdos5.erdos_5.variants.pintz.R1
section

/-! A finite pattern theorem only for rapidly separated shifts in the unit
interval suffices. If a closed set misses points arbitrarily close to zero
from the right, inductively choose smaller such points so that every positive
difference also stays in the open complement. -/

namespace OMA.R_Erdos5_erdos_5_variants_pintz_R1

open Erdos5 Filter Real Set
open scoped Topology

/-- A weak finite-shift sieve restricted to positive, lacunary shifts below one. -/
def H1 : Prop := ∃ m : ℕ, ∀ β : Fin (m+2) → ℝ, (∀ i, 0 < β i ∧ β i < 1) →
    (∀ i j, i<j → 2*β i < β j) → ∃ i j, i<j ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
    Tendsto (fun k => (primeGap (n k):ℝ) / log (Nat.nth Nat.Prime (n k))) atTop (𝓝 (β j-β i))

/-- Prime and index logarithms are asymptotically equivalent. -/
def H2 : Prop := Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n) / log n) atTop (𝓝 1)

lemma avoid {S : Set ℝ} (closed : IsClosed S) (miss : ∃ᶠ x in 𝓝[>] (0:ℝ), x ∉ S)
    (m : ℕ) : ∃ β : Fin m → ℝ, (∀ i, 0 < β i ∧ β i < 1 ∧ β i ∉ S) ∧
      ∀ i j, i<j → 2*β i < β j ∧ β j-β i ∉ S := by
  induction m with
  | zero => exact ⟨Fin.elim0,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i)⟩
  | succ m ih =>
    obtain ⟨β,hβ,old⟩ := ih
    have nb (i : Fin m) : ∀ᶠ y in 𝓝[>] (0:ℝ), 2*y < β i ∧ β i-y ∉ S := by
      have h₁ : ∀ᶠ y in 𝓝[>] (0:ℝ), y < β i/2 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [(hβ i).1]))
      have h₂ : Tendsto (fun y : ℝ => β i-y) (𝓝[>] 0) (𝓝 (β i)) := by
        have idh : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [sub_zero] using (tendsto_const_nhds (x := β i)).sub idh
      filter_upwards [h₁,h₂ (closed.isOpen_compl.mem_nhds (hβ i).2.2)] with y hy h
      exact ⟨by linarith,h⟩
    have near : ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨y,hy,hy01,hyβ⟩ := (miss.and_eventually (near.and
      (eventually_all.mpr nb))).exists
    refine ⟨Fin.cons y β,?_,?_⟩
    · intro i
      exact Fin.cases ⟨hy01.1,hy01.2,hy⟩ hβ i
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
      · intro h; exact (lt_irrefl _ h).elim
      · intro _; exact hyβ b
      · intro h; exact (Fin.not_lt_zero _ h).elim
      · intro h; exact old a b (Fin.succ_lt_succ_iff.mp h)
end OMA.R_Erdos5_erdos_5_variants_pintz_R1
end
-- STEP Erdos5.erdos_5.variants.pintz.R1.H2
example : OMA.R_Erdos5_erdos_5_variants_pintz_R1.H2 := by
  unfold OMA.R_Erdos5_erdos_5_variants_pintz_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos5.erdos_5.variants.pintz.R1.H2
-- END Erdos5.erdos_5.variants.pintz.R1

-- BEGIN Erdos50.erdos_50_singular.R1
section

-- Reduction Erdos50.erdos_50_singular.R1 of Erdős Problem 50 — erdos 50 singular
-- Credit: @tamoghnokandar
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split: H1 is the continuity half (the distribution has no atoms), H2 is the singularity half
-- (derivative zero almost everywhere), which may assume continuity.

namespace OMA.R_Erdos50_erdos_50_singular_R1

/-- The distribution function of `φ(n)/n` is continuous on `[0, 1]`. -/
def H1 : Prop :=
  ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ContinuousOn f (Set.Icc 0 1)

/-- Given continuity, its derivative within `[0, 1]` vanishes almost everywhere on `[0, 1]`. -/
def H2 : Prop :=
  ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ContinuousOn f (Set.Icc 0 1) →
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      derivWithin f (Set.Icc 0 1) x = 0
end OMA.R_Erdos50_erdos_50_singular_R1
end
-- STEP Erdos50.erdos_50_singular.R1.H1
example : OMA.R_Erdos50_erdos_50_singular_R1.H1 := by
  unfold OMA.R_Erdos50_erdos_50_singular_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos50.erdos_50_singular.R1.H1
-- END Erdos50.erdos_50_singular.R1

-- BEGIN Erdos500.erdos_500.variants.turan_conjecture.R1
section

/-! Turán's conjecture says that the largest number of triples on n vertices with no complete
3-graph on 4 vertices is asymptotic to (5/9) (n choose 3). The asymptotic lower bound is known:
it is Turán's construction, the catalogue's solved variant
Erdos500.erdos_500.variants.lower_bound. The matching asymptotic upper bound is the open part
(the best known constant is 0.561666, see Erdos500.erdos_500.variants.upper_bound). -/

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1

open Filter Asymptotics

/-- Turán's construction: the extremal number is at least (5/9 - eps) (n choose 3). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (5 / 9 - ε) * (n.choose 3 : ℝ) ≤ Hypergraph.cliqueExtremalNumber n 3 4

/-- The open upper bound: the extremal number is at most (5/9 + eps) (n choose 3). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)
end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1
end
-- STEP Erdos500.erdos_500.variants.turan_conjecture.R1.H1
example : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1.H1 := by
  unfold OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos500.erdos_500.variants.turan_conjecture.R1.H1
-- END Erdos500.erdos_500.variants.turan_conjecture.R1

-- BEGIN Erdos507.erdos_507.variants.upper_cpz24.R1
section

/-!
# From short pairs and off-diagonal incidences to the Heilbronn bound

The two hypotheses use the same ambient size n. The first is an elementary
packing problem in the disk. The second is the assigned-line estimate of
Cohen, Pohoata and Zakharov, in coordinate distance, with floor(n/8) points.
The determinant argument below eliminates the parameter along the line.
-/

namespace OMA.R_Erdos507_erdos_507_variants_upper_cpz24_R1

open Asymptotics Filter Topology Erdos507
open scoped EuclideanGeometry

private lemma area_of_near_line (a b c : ℝ²) (t s r : ℝ)
    (hs : ∀ k : Fin 2, |b k - a k| ≤ s)
    (hr : ∀ k : Fin 2, |c k - a k - t * (b k - a k)| ≤ r) :
    |EuclideanGeometry.triangle_area a b c| ≤ s * r := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs 0)
  have prod (j k : Fin 2) :
      |(b j - a j) * (c k - a k - t * (b k - a k))| ≤ s * r := by
    rw [abs_mul]
    exact mul_le_mul (hs j) (hr k) (abs_nonneg _) hs0
  have hdet : EuclideanGeometry.triangle_area a b c =
      ((b 0 - a 0) * (c 1 - a 1 - t * (b 1 - a 1)) -
       (b 1 - a 1) * (c 0 - a 0 - t * (b 0 - a 0))) / 2 := by
    rw [EuclideanGeometry.triangle_area_eq_det, Matrix.det_fin_three]
    simp
    ring
  rw [hdet, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (by norm_num)]
  refine (abs_sub _ _).trans ?_
  linarith [prod 0 1, prod 1 0]

private lemma triple_injective {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    Function.Injective (![(j, false), (j, true), (i, false)] : Fin 3 → Fin m × Bool) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | simp [hij, Ne.symm hij] at hab

/-- A positive fraction of the points can be paired disjointly with both
coordinate differences of each pair of order at most the inverse square root. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℝ²,
    S.card = n → (S : Set ℝ²) ⊆ Metric.closedBall 0 1 →
    ∃ p : (Fin (n / 8) × Bool) ↪ ℝ², (∀ k, p k ∈ S) ∧
      ∀ j (k : Fin 2), |p (j, true) k - p (j, false) k| ≤ A / (n : ℝ) ^ ((1 : ℝ) / 2)

/-- Among distinct points, each assigned a nonzero line direction, some point
is close to a different point's line. The two inequalities measure distance in
the coordinate maximum norm. The line directions need no normalization. -/
def H2 : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∃ B : ℝ, 0 < B ∧
    ∀ᶠ n : ℕ in atTop, ∀ x d : Fin (n / 8) → ℝ²,
      Function.Injective x → (∀ i, x i ∈ Metric.closedBall 0 1) → (∀ i, d i ≠ 0) →
      ∃ i j, i ≠ j ∧ ∃ t : ℝ, ∀ k : Fin 2,
        |x i k - x j k - t * d j k| ≤ B / (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ e n
end OMA.R_Erdos507_erdos_507_variants_upper_cpz24_R1
end
-- STEP Erdos507.erdos_507.variants.upper_cpz24.R1.H1
example : OMA.R_Erdos507_erdos_507_variants_upper_cpz24_R1.H1 := by
  unfold OMA.R_Erdos507_erdos_507_variants_upper_cpz24_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos507.erdos_507.variants.upper_cpz24.R1.H1
-- END Erdos507.erdos_507.variants.upper_cpz24.R1

-- BEGIN Erdos509.erdos_509.R1
section

open Polynomial

namespace OMA.R_Erdos509_erdos_509_R1

def H1 : Prop :=
  ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
    IsConnected {z : ℂ | ‖f.eval z‖ ≤ 1} → (∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι))

def H2 : Prop :=
  ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 → (∀ a ∈ f.roots, ‖a - f.roots.sum / (f.natDegree : ℂ)‖ ≤ Real.sqrt 3) → (∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι))

def H3 : Prop :=
  ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 → (∃ g h : ℂ[X], g.Monic ∧ h.Monic ∧
    0 < g.natDegree ∧ g.natDegree < f.natDegree ∧
    0 < h.natDegree ∧ h.natDegree < f.natDegree ∧ f = g * h ∧
    ∀ a ∈ g.roots, ∀ b ∈ h.roots, (5 : ℝ) / 2 ≤ ‖a - b‖) →
    (∀ g : ℂ[X], g.Monic → g.natDegree ≠ 0 → g.natDegree < f.natDegree →
      (∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖g.eval z‖ ≤ 1} 2 ι))) → (∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι))

def H4 : Prop :=
  ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
    ¬ IsConnected {z : ℂ | ‖f.eval z‖ ≤ 1} → ¬ (∀ a ∈ f.roots, ‖a - f.roots.sum / (f.natDegree : ℂ)‖ ≤ Real.sqrt 3) → ¬ (∃ g h : ℂ[X], g.Monic ∧ h.Monic ∧
    0 < g.natDegree ∧ g.natDegree < f.natDegree ∧
    0 < h.natDegree ∧ h.natDegree < f.natDegree ∧ f = g * h ∧
    ∀ a ∈ g.roots, ∀ b ∈ h.roots, (5 : ℝ) / 2 ≤ ‖a - b‖) → (∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι))
end OMA.R_Erdos509_erdos_509_R1
end
-- STEP Erdos509.erdos_509.R1.H1
example : OMA.R_Erdos509_erdos_509_R1.H1 := by
  unfold OMA.R_Erdos509_erdos_509_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos509.erdos_509.R1.H1
-- STEP Erdos509.erdos_509.R1.H2
example : OMA.R_Erdos509_erdos_509_R1.H2 := by
  unfold OMA.R_Erdos509_erdos_509_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos509.erdos_509.R1.H2
-- STEP Erdos509.erdos_509.R1.H3
example : OMA.R_Erdos509_erdos_509_R1.H3 := by
  unfold OMA.R_Erdos509_erdos_509_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos509.erdos_509.R1.H3
-- END Erdos509.erdos_509.R1

-- BEGIN Erdos525.erdos_525.variants.konyagin_schlag.R1
section

/- Split the uniform small-value estimate into its even and odd degree cases. -/
open Filter Real

namespace OMA.R_Erdos525_erdos_525_variants_konyagin_schlag_R1

def H1 : Prop := ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  Erdos525.prob (2 * n) (fun f ↦ Erdos525.m f ≤ ε / √(2 * n : ℕ)) ≤ C * ε

def H2 : Prop := ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  Erdos525.prob (2 * n + 1) (fun f ↦ Erdos525.m f ≤ ε / √(2 * n + 1 : ℕ)) ≤ C * ε
end OMA.R_Erdos525_erdos_525_variants_konyagin_schlag_R1
end
-- STEP Erdos525.erdos_525.variants.konyagin_schlag.R1.H1
example : OMA.R_Erdos525_erdos_525_variants_konyagin_schlag_R1.H1 := by
  unfold OMA.R_Erdos525_erdos_525_variants_konyagin_schlag_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos525.erdos_525.variants.konyagin_schlag.R1.H1
-- STEP Erdos525.erdos_525.variants.konyagin_schlag.R1.H2
example : OMA.R_Erdos525_erdos_525_variants_konyagin_schlag_R1.H2 := by
  unfold OMA.R_Erdos525_erdos_525_variants_konyagin_schlag_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos525.erdos_525.variants.konyagin_schlag.R1.H2
-- END Erdos525.erdos_525.variants.konyagin_schlag.R1

-- BEGIN Erdos535.erdos_535.R1
section

/-!
Reduction of the conjectured upper bound to a uniform exponential bound for
integers with a fixed number of prime factors, an elementary arithmetic
extraction statement, and a numerical cutoff estimate.

For H2, remove the prime factors smaller than y. Their exponent vectors have
at most (L + 1)^y possibilities. The remaining part has at most K prime factors
when N < y^(K + 1). A largest fiber gives the stated extraction.

For H3, the intended cutoff is y approximately sqrt(log N), with L just above
log N / log 2 and K just above log N / log y. The logarithm of the extraction
cost is then O(log N / log log N).

The role of the stronger multiplicity-sensitive sunflower conjecture in this
problem is recorded in P. Erdős, Problems and Results on Combinatorial Number
Theory (1973), printed page 123, section 4, equations (4.1) and (4.3).
https://www.renyi.hu/~p_erdos/1973-21.pdf
-/

namespace OMA.R_Erdos535_erdos_535_R1

open Erdos535 Filter Real

/-- A uniform exponential bound for each fixed value of Ω. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (k : ℕ) (A : Finset ℕ),
      AllBigOmega k A → NoConstantPairwiseGcdCoprimeSubsets r A →
      (A.card : ℝ) ≤ C ^ k

/-- Extract a large layer after removing the small-prime part. -/
def H2 : Prop :=
  ∀ (N y L K : ℕ), 2 ≤ y → N < 2 ^ L → N < y ^ (K + 1) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      ∃ (s k : ℕ) (B : Finset ℕ),
        0 < s ∧ k ≤ K ∧ AllBigOmega k B ∧
        A.card ≤ (L + 1) ^ y * (K + 1) * B.card ∧
        ∀ b ∈ B, s * b ∈ A

/-- Choose cutoffs whose counting cost has the required order of growth. -/
def H3 : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      ∃ (y L K : ℕ), 2 ≤ y ∧ N < 2 ^ L ∧ N < y ^ (K + 1) ∧
        ((((L + 1) ^ y * (K + 1) : ℕ) : ℝ) * C ^ K) ≤
          (N : ℝ) ^ (c / log (log (N : ℝ)))

/-- Any common gcd among the quotient integers lifts under a common scale.
The original forbidden condition is stronger than the condition on quotients,
so this step requires no coprimality assumption on the scale. -/
lemma noConstant_of_scaled_members {r s : ℕ} {A B : Finset ℕ}
    (hs : 0 < s)
    (hA : ∀ S ⊆ A, S.card = r →
      ¬ (∃ d, (S : Set ℕ).Pairwise (fun a b => Nat.gcd a b = d)))
    (hBA : ∀ b ∈ B, s * b ∈ A) :
    NoConstantPairwiseGcdCoprimeSubsets r B := by
  classical
  intro S hSB hSr
  rintro ⟨d, _, hpair, _⟩
  let T := S.image (fun b => s * b)
  have hinj : Function.Injective (fun b : ℕ => s * b) := by
    intro b c hbc
    exact Nat.eq_of_mul_eq_mul_left hs hbc
  have hTA : T ⊆ A := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact hBA b (hSB hb)
  have hTr : T.card = r := by
    rw [Finset.card_image_of_injective S hinj, hSr]
  apply hA T hTA hTr
  refine ⟨s * d, ?_⟩
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
  have hxz : x ≠ z := fun h => hab (congrArg (fun q => s * q) h)
  rw [Nat.gcd_mul_left, hpair hx hz hxz]

/-- The arithmetic extraction and the uniform layer estimate give a finite
bound, before making any asymptotic choice of the cutoffs. -/
lemma finite_bound (hExtract : H2) {r N y L K : ℕ} {C : ℝ}
    (hC : 1 ≤ C)
    (hLayer : ∀ (k : ℕ) (B : Finset ℕ),
      AllBigOmega k B → NoConstantPairwiseGcdCoprimeSubsets r B →
      (B.card : ℝ) ≤ C ^ k)
    (hy : 2 ≤ y) (hL : N < 2 ^ L) (hK : N < y ^ (K + 1))
    (A : Finset ℕ) (hAN : A ⊆ Finset.Icc 1 N)
    (hA : ∀ S ⊆ A, S.card = r →
      ¬ (∃ d, (S : Set ℕ).Pairwise (fun a b => Nat.gcd a b = d))) :
    (A.card : ℝ) ≤ (((L + 1) ^ y * (K + 1) : ℕ) : ℝ) * C ^ K := by
  obtain ⟨s, k, B, hs, hk, hB, hsize, hBA⟩ :=
    hExtract N y L K hy hL hK A hAN
  have hfree : NoConstantPairwiseGcdCoprimeSubsets r B :=
    noConstant_of_scaled_members hs hA hBA
  have hBbound : (B.card : ℝ) ≤ C ^ K :=
    (hLayer k B hB hfree).trans (pow_le_pow_right₀ hC hk)
  have hsizeR : (A.card : ℝ) ≤
      (((L + 1) ^ y * (K + 1) : ℕ) : ℝ) * (B.card : ℝ) := by
    exact_mod_cast hsize
  exact hsizeR.trans (mul_le_mul_of_nonneg_left hBbound (by positivity))

/-- The supremum defining f is attained by a finite family. -/
lemma exists_extremal {r N : ℕ} (hr : 0 < r) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ S ⊆ A, S.card = r →
        ¬ (∃ d, (S : Set ℕ).Pairwise (fun a b => Nat.gcd a b = d))) ∧
      A.card = f r N := by
  classical
  let D := {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = r →
      ¬ (∃ d, (S : Set ℕ).Pairwise (fun a b => Nat.gcd a b = d))) ∧
    A.card = k}
  have hne : D.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro S hS hSr
    have he : S = ∅ := Finset.subset_empty.mp hS
    simp only [he, Finset.card_empty] at hSr
    omega
  have hbounded : BddAbove D := by
    refine ⟨N, ?_⟩
    rintro k ⟨A, hAN, _, rfl⟩
    simpa using Finset.card_le_card hAN
  exact Nat.sSup_mem hne hbounded
end OMA.R_Erdos535_erdos_535_R1
end
-- STEP Erdos535.erdos_535.R1.H2
example : OMA.R_Erdos535_erdos_535_R1.H2 := by
  unfold OMA.R_Erdos535_erdos_535_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos535.erdos_535.R1.H2
-- STEP Erdos535.erdos_535.R1.H3
example : OMA.R_Erdos535_erdos_535_R1.H3 := by
  unfold OMA.R_Erdos535_erdos_535_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos535.erdos_535.R1.H3
-- END Erdos535.erdos_535.R1

-- BEGIN Erdos535.erdos_535.variants.sunflower_strong.R1
section

/-! The fixed-petal sunflower bound transfers to integers via prime-exponent thinning. -/

namespace OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R1

open Erdos535

def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℕ, 1 ≤ C ∧
    ∀ (k : ℕ) (F : Finset (Finset ℕ)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset ℕ,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

def H2 : Prop :=
  ∀ (r k : ℕ) (A : Finset ℕ), AllBigOmega k A →
    ∃ B ⊆ A, A.card ≤ 2 ^ k * B.card ∧
      ∃ enc : ℕ → Finset ℕ, Set.InjOn enc (B : Set ℕ) ∧
        (∀ n ∈ B, (enc n).card = k) ∧
        (∀ S ⊆ B, S.card = r →
          (∃ K : Finset ℕ,
            (S : Set ℕ).Pairwise (fun a b => enc a ∩ enc b = K)) →
          ∃ d, 0 < d ∧ (S : Set ℕ).Pairwise (fun a b => Nat.gcd a b = d) ∧
            ∀ a ∈ S, ∃ b, a = d * b ∧ Nat.gcd b d = 1)
end OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R1
end
-- STEP Erdos535.erdos_535.variants.sunflower_strong.R1.H2
example : OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R1.H2 := by
  unfold OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos535.erdos_535.variants.sunflower_strong.R1.H2
-- END Erdos535.erdos_535.variants.sunflower_strong.R1

-- BEGIN Erdos542.erdos_542.variants.one_add_little_o.R2
section

/-!
A refinement by multiples reduces the reciprocal-sum problem to bounded
quotients. A near-unit packing inside each parent's multiples retains almost
all its reciprocal weight. Different parents have disjoint descendants.

The first hypothesis follows on paper by iterating Weingartner's family B(x)
(Theorem 2 of arXiv:2310.13038). Its elements exceed the square root of x,
and its reciprocal-weight deficit is O(1/log x). The second hypothesis is the
remaining estimate, with the multiplier cutoff fixed before the limit in n.
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2

open Erdos542 Finset Filter
open scoped Topology

/-- At every scale, capture almost unit reciprocal weight near the top of the interval. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, 1 ≤ K ∧ ∀ x : ℕ, 1 ≤ x →
    ∃ B : Finset ℕ, IsLcmFree x B ∧ (∀ b ∈ B, x < K*b) ∧
      1 - η ≤ ∑ b ∈ B, (1 : ℝ) / b

/-- For each fixed cutoff, bound packings whose allowed multipliers are below it. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset ℕ, IsLcmFree n A → (∀ a ∈ A, n < K*a) →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + η

/-- Dilating a packing at each parent preserves separation and multiplies weights. -/
theorem refine_packing (n K : ℕ) (η : ℝ) (A : Finset ℕ) (hA : IsLcmFree n A)
    (pack : ∀ x : ℕ, 1 ≤ x → ∃ B : Finset ℕ, IsLcmFree x B ∧
      (∀ b ∈ B, x < K*b) ∧ 1 - η ≤ ∑ b ∈ B, (1 : ℝ) / b) :
    ∃ D : Finset ℕ, IsLcmFree n D ∧ (∀ d ∈ D, n < K*d) ∧
      (1-η) * (∑ a ∈ A, (1 : ℝ)/a) ≤ ∑ d ∈ D, (1 : ℝ)/d := by
  classical
  have pa {a : ℕ} (ha : a ∈ A) : 0 < a := (mem_Icc.mp (hA.1 ha)).1
  have avail (a : ℕ) : ∃ B : Finset ℕ, a ∈ A →
      IsLcmFree (n/a) B ∧ (∀ b ∈ B, n/a < K*b) ∧ 1-η ≤ ∑ b ∈ B, (1 : ℝ)/b := by
    by_cases ha : a ∈ A
    · obtain ⟨B,hB⟩ := pack (n/a) ((Nat.le_div_iff_mul_le (pa ha)).mpr
        (by simpa using (mem_Icc.mp (hA.1 ha)).2))
      exact ⟨B, fun _ => hB⟩
    · exact ⟨∅, fun h => (ha h).elim⟩
  choose B hB using avail
  let fam (a : ℕ) := (B a).image (a*·)
  have bounds {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B a) :
      0 < a*b ∧ a*b ≤ n := by
    have hb' := mem_Icc.mp ((hB a ha).1.1 hb)
    exact ⟨Nat.mul_pos (pa ha) hb'.1, by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le (pa ha)).mp hb'.2⟩
  have distinct {a c z : ℕ} (ha : a ∈ A) (hc : c ∈ A) (hac : a ≠ c)
      (hz : 0 < z) (haz : a ∣ z) (hcz : c ∣ z) : n < z :=
    (hA.2 ha hc hac).trans_le (Nat.le_of_dvd hz (Nat.lcm_dvd haz hcz))
  have disj : (A : Set ℕ).PairwiseDisjoint fam := by
    intro a ha c hc hac
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨e,_,he⟩ := mem_image.mp hz'
    have bound := bounds ha hb
    exact (Nat.not_lt_of_ge bound.2) (distinct ha hc hac bound.1 ⟨_,rfl⟩ ⟨e,he.symm⟩)
  refine ⟨A.biUnion fam, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨a,ha,hd⟩ := mem_biUnion.mp hd
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr (bounds ha hb)
  · intro d hd e he hde
    obtain ⟨a,ha,hd⟩ := mem_biUnion.mp hd
    obtain ⟨c,hc,he⟩ := mem_biUnion.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    by_cases h : a = c
    · subst c
      have ht' : b ≠ t := fun hh => hde (by rw [hh])
      have hl := (hB a ha).1.2 hb ht ht'
      rw [Nat.lcm_mul_left]
      simpa [mul_comm] using (Nat.div_lt_iff_lt_mul (pa ha)).mp hl
    · exact distinct ha hc h (Nat.lcm_pos (bounds ha hb).1 (bounds hc ht).1)
        (dvd_trans (dvd_mul_right a b) (Nat.dvd_lcm_left _ _))
        (dvd_trans (dvd_mul_right c t) (Nat.dvd_lcm_right _ _))
  · intro d hd
    obtain ⟨a,ha,hd⟩ := mem_biUnion.mp hd
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (Nat.div_lt_iff_lt_mul (pa ha)).mp ((hB a ha).2.1 b hb)
  · rw [Finset.mul_sum, Finset.sum_biUnion disj]
    apply Finset.sum_le_sum
    intro a ha
    change _ ≤ ∑ d ∈ (B a).image (a*·), (1 : ℝ)/d
    rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (pa ha) h)]
    calc (1-η) * (1/(a:ℝ)) ≤ (∑ b ∈ B a, (1:ℝ)/b) * (1/(a:ℝ)) :=
            mul_le_mul_of_nonneg_right (hB a ha).2.2 (by positivity)
      _ = _ := by simp [Finset.mul_sum, one_div, mul_comm]
end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2
end
-- STEP Erdos542.erdos_542.variants.one_add_little_o.R2.H1
example : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2.H1 := by
  unfold OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos542.erdos_542.variants.one_add_little_o.R2.H1
-- END Erdos542.erdos_542.variants.one_add_little_o.R2

-- BEGIN Erdos545.erdos_545.R1
section

-- Reduction Erdos545.erdos_545.R1 of Erdős Problem 545
-- Credit: @Oceanswave

/-!
# Handshaking & Canonical `Fin v` Reduction of Erdős Problem 545 (Erdős–Graham Ramsey Extremality)

Reduces Erdős Problem 545 (maximal diagonal Ramsey number `R(G)` among isolate-free graphs `G` with
`m = C(n, 2) + t` edges) into two exact, lossless components:
1. `H1`: **Handshaking Vertex Bound & Isomorphism Canonicalization** — every finite isolate-free
   graph `G` on an arbitrary `V : Type` with `m` edges has at most `2 * m` vertices and is
   isomorphic to an isolate-free `m`-edge graph `G'` on `Fin v` (`v ≤ 2 * m`) with identical
   diagonal Ramsey number `R(G) = R(G')`.
2. `H2`: **Canonical `Fin v` Ramsey Extremality Core** — the exact Erdős–Graham inequality
   restricted to canonical graphs on `Fin v` with `v ≤ 2 * m`.
-/

namespace OMA.R_Erdos545_erdos_545_R1

open Filter SimpleGraph
open scoped Classical

/-- Handshaking vertex bound and isomorphism canonicalization: any isolate-free graph `G` with `m`
edges on a finite type `V` is Ramsey-equivalent to an isolate-free `m`-edge graph `G'` on `Fin v`
with `v ≤ 2 * m`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, 0 < G.degree v) →
    G.edgeSet.ncard = m →
    ∃ (v : ℕ) (G' : SimpleGraph (Fin v)),
      v ≤ 2 * m ∧
      (∀ x : Fin v, 0 < G'.degree x) ∧
      G'.edgeSet.ncard = m ∧
      SimpleGraph.diagonalGraphRamsey G = SimpleGraph.diagonalGraphRamsey G'

/-- Canonical `Fin v` Erdős–Graham Ramsey extremality core: for sufficiently large
`m = n.choose 2 + t` (`t < n`), every isolate-free `m`-edge graph on `Fin v` (`v ≤ 2 * m`)
satisfies `R(G) ≤ R(knPlusTEdges n t)`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (n t : ℕ), t < n → m = n.choose 2 + t →
    ∀ (v : ℕ), v ≤ 2 * m → ∀ (G : SimpleGraph (Fin v)),
      (∀ x : Fin v, 0 < G.degree x) →
      G.edgeSet.ncard = m →
      SimpleGraph.diagonalGraphRamsey G ≤
        SimpleGraph.diagonalGraphRamsey (Erdos545.knPlusTEdges n t)
end OMA.R_Erdos545_erdos_545_R1
end
-- STEP Erdos545.erdos_545.R1.H1
example : OMA.R_Erdos545_erdos_545_R1.H1 := by
  unfold OMA.R_Erdos545_erdos_545_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos545.erdos_545.R1.H1
-- END Erdos545.erdos_545.R1

-- BEGIN Erdos551.erdos_551.R1
section

-- Credit: @my-other-github-account. Threshold split from OpenAI, Apache-2.0,
-- openai/math@3344da59991ed94f9ba711217b29c1d760badfa6, lean/OAI/Combinatorics/Ramsey/CycleClique.
-- At k ≥ 19, a minimal expanding counterexample has clique number at least nine,
-- so the large-clique argument applies; shorter cycles require finite certificates.
namespace OMA.R_Erdos551_erdos_551_R1
open SimpleGraph

def H1 : Prop := ∀ k n : ℕ, 19 ≤ k → 3 ≤ n → n ≤ k →
  graphRamsey (cycleGraph k) (completeGraph (Fin n)) = (k-1)*(n-1)+1

def H2 : Prop := ∀ k n : ℕ, k ≤ 18 → 3 ≤ n → n ≤ k → ¬ (n = 3 ∧ k = 3) →
  graphRamsey (cycleGraph k) (completeGraph (Fin n)) = (k-1)*(n-1)+1
end OMA.R_Erdos551_erdos_551_R1
end
-- STEP Erdos551.erdos_551.R1.H1
example : OMA.R_Erdos551_erdos_551_R1.H1 := by
  unfold OMA.R_Erdos551_erdos_551_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos551.erdos_551.R1.H1
-- STEP Erdos551.erdos_551.R1.H2
example : OMA.R_Erdos551_erdos_551_R1.H2 := by
  unfold OMA.R_Erdos551_erdos_551_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos551.erdos_551.R1.H2
-- END Erdos551.erdos_551.R1

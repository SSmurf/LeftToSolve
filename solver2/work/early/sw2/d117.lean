import Mathlib
import FormalConjectures.ErdosProblems.«651»
import FormalConjectures.ErdosProblems.«652»
import FormalConjectures.ErdosProblems.«657»
import FormalConjectures.ErdosProblems.«660»
import FormalConjectures.ErdosProblems.«661»
import FormalConjectures.ErdosProblems.«667»
import FormalConjectures.ErdosProblems.«668»
import FormalConjectures.ErdosProblems.«670»
import FormalConjectures.ErdosProblems.«672»
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
set_option maxHeartbeats 40000

-- BEGIN Erdos651.erdos_651.variants.subexponential.R1
section

/-!
The bound (1 + c)^n in every dimension k ≥ 3 is derived from two published facts:
the Pohoata-Zakharov theorem in dimension three, f_3(n) ≤ 2^(εn) for every ε > 0
and all large n (arXiv:2208.04878, Theorem 1.1), and Valtr's projection inequality
f_(k+1)(n) ≤ f_k(n). The derivation takes ε = log_2 (1 + c).
-/
open Filter

namespace OMA.R_Erdos651_erdos_651_variants_subexponential_R1

def H1 : Prop := ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  (Erdos651.f 3 n : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ))

def H2 : Prop := ∀ k n : ℕ, 3 ≤ k → Erdos651.f (k + 1) n ≤ Erdos651.f k n
end OMA.R_Erdos651_erdos_651_variants_subexponential_R1
end
-- STEP Erdos651.erdos_651.variants.subexponential.R1.H1
example : OMA.R_Erdos651_erdos_651_variants_subexponential_R1.H1 := by
  unfold OMA.R_Erdos651_erdos_651_variants_subexponential_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos651.erdos_651.variants.subexponential.R1.H1
-- STEP Erdos651.erdos_651.variants.subexponential.R1.H2
example : OMA.R_Erdos651_erdos_651_variants_subexponential_R1.H2 := by
  unfold OMA.R_Erdos651_erdos_651_variants_subexponential_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos651.erdos_651.variants.subexponential.R1.H2
-- END Erdos651.erdos_651.variants.subexponential.R1

-- BEGIN Erdos652.erdos_652.variants.order_sqrt.R1
section

/-! # The order of the kth pinned distance count

Two finite geometric inputs suffice: an incidence bound at arbitrarily large sizes for
each fixed number of centers, and a rectangular circle-grid construction. The incidence
bound counts the zero distance; the definition of the admissible constants excludes it.
Credit: @JaviSoto. -/

namespace OMA.R_Erdos652_erdos_652_variants_order_sqrt_R1

open Filter Finset Erdos652
open scoped EuclideanGeometry Classical

/-- A restricted version of Mathialagan's pinned incidence bound: the centers are in the
point set, and only arbitrarily large sizes are required for each fixed k. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k → ∃ᶠ n : ℕ in atTop,
    ∀ P Q : Finset ℝ², P ⊆ Q → P.card = k → Q.card = n →
      ∃ p ∈ P, c * Real.sqrt ((k : ℝ) * n) ≤ ((Q.image fun q => dist q p).card : ℝ)

/-- A rectangular circle grid of height k*m supplies enough points while keeping the
number of radii at each of its k centers linear in k*m. -/
def H2 : Prop :=
  ∀ k n m : ℕ, k ≤ n → n ≤ m * (k * m) →
    ∃ pts : Finset ℝ², pts.card = n ∧ k ≤
      (pts.filter fun p => distinctDistancesFrom pts p ≤ k + 3*k*m).card

open Filter

private lemma all_distances_le_twice (Q : Finset ℝ²) (hQ : 2 ≤ Q.card) {p : ℝ²} (hp : p ∈ Q) :
    (Q.image fun q => dist q p).card ≤ 2 * distinctDistancesFrom Q p := by
  classical
  let D := (Q.erase p).image fun q => dist q p
  have hd : distinctDistancesFrom Q p = D.card := by
    unfold distinctDistancesFrom
    apply congrArg Finset.card
    ext d
    simp only [D, Finset.mem_image, Finset.mem_erase]
  have hpos : 0 < D.card := Finset.card_pos.mpr
    ((Finset.erase_nonempty hp).mpr (Finset.one_lt_card_iff_nontrivial.mp hQ) |>.image _)
  have he : Q.image (fun q => dist q p) = insert 0 D := by
    calc
      _ = (insert p (Q.erase p)).image (fun q => dist q p) := by rw [insert_erase hp]
      _ = _ := by rw [image_insert, dist_self]
  rw [hd, he]
  have := Finset.card_insert_le 0 D
  omega

private lemma admissible_lower {c : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (h : ∃ᶠ n : ℕ in atTop, ∀ P Q : Finset ℝ², P ⊆ Q → P.card = k → Q.card = n →
      ∃ p ∈ P, c * Real.sqrt ((k : ℝ) * n) ≤ ((Q.image fun q => dist q p).card : ℝ))
    {a : ℝ} (ha : AdmissibleConstant k a) : c / 2 * Real.sqrt k ≤ a := by
  classical
  obtain ⟨n, hinc, ⟨Q, hcard, hgood⟩, hn⟩ := ((h.and_eventually
    (ha.2.and (eventually_ge_atTop 2))).exists)
  obtain ⟨P, hsub, hP⟩ := Finset.exists_subset_card_eq hgood
  have hPQ : P ⊆ Q := hsub.trans (Finset.filter_subset _ _)
  obtain ⟨p, hp, hlow⟩ := hinc P Q hPQ hP hcard
  have hpQ := hPQ hp
  have hu := (Finset.mem_filter.mp (hsub hp)).2
  have hd : ((Q.image fun q => dist q p).card : ℝ) ≤
      2 * (distinctDistancesFrom Q p : ℝ) := by
    exact_mod_cast all_distances_le_twice Q (by omega) hpQ
  rw [Real.sqrt_mul (by positivity : 0 ≤ (k : ℝ))] at hlow
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  by_contra! hbad
  have hcontra := mul_lt_mul_of_pos_right hbad hs
  linarith only [hlow.trans hd, hu, hcontra]

/-- Choose the grid width one above the integer square root of n/k. -/
private lemma admissible_of_rectangle (rect : H2)
    (k : ℕ) (hk : 2 ≤ k) : Erdos652.AdmissibleConstant k (8 * Real.sqrt k) := by
  classical
  have hkpos : 0 < k := by omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast hkpos
  refine ⟨by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hkn
  let d := (n / k).sqrt
  let m := d + 1
  have hdlt : (n / k).sqrt < m := Nat.lt_succ_self _
  have hlarge : n < m * m * k := (Nat.div_lt_iff_lt_mul hkpos).mp (Nat.sqrt_lt.mp hdlt)
  have hsize : n ≤ m * (k * m) := by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hlarge.le
  obtain ⟨pts, hpts, hgood⟩ := rect k n m hkn hsize
  refine ⟨pts, hpts, hgood.trans (card_le_card ?_)⟩
  intro p hp
  obtain ⟨hpp, hcount⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hpp, ?_⟩
  have hdsq : d*d*k ≤ n := (Nat.mul_le_mul_right k (Nat.sqrt_le (n/k))).trans (Nat.div_mul_le_self n k)
  have hdsqr : (d : ℝ)*(d : ℝ)*(k : ℝ) ≤ n := by exact_mod_cast hdsq
  have hdroot : (d : ℝ) * Real.sqrt k ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hkr.le, sq]
    exact hdsqr
  have hdprod : (k : ℝ)*d ≤ Real.sqrt k * Real.sqrt n := by
    calc (k : ℝ)*d = (Real.sqrt k * Real.sqrt k) * d :=
           congrArg (fun x : ℝ => x * d) (Real.mul_self_sqrt hkr.le).symm
         _ = Real.sqrt k * ((d : ℝ) * Real.sqrt k) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hdroot (Real.sqrt_nonneg _)
  have hknr : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hkprod : (k : ℝ) ≤ Real.sqrt k * Real.sqrt n := by
    calc (k : ℝ) = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hkr.le).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hknr) (Real.sqrt_nonneg _)
  have hreal : (distinctDistancesFrom pts p : ℝ) ≤ k + 3*(k:ℝ)*((d:ℝ)+1) := by
    exact_mod_cast hcount
  linarith
end OMA.R_Erdos652_erdos_652_variants_order_sqrt_R1
end
-- STEP Erdos652.erdos_652.variants.order_sqrt.R1.H1
example : OMA.R_Erdos652_erdos_652_variants_order_sqrt_R1.H1 := by
  unfold OMA.R_Erdos652_erdos_652_variants_order_sqrt_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos652.erdos_652.variants.order_sqrt.R1.H1
-- STEP Erdos652.erdos_652.variants.order_sqrt.R1.H2
example : OMA.R_Erdos652_erdos_652_variants_order_sqrt_R1.H2 := by
  unfold OMA.R_Erdos652_erdos_652_variants_order_sqrt_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos652.erdos_652.variants.order_sqrt.R1.H2
-- END Erdos652.erdos_652.variants.order_sqrt.R1

-- BEGIN Erdos657.erdos_657.variants.dim_one_lower.R1
section

/-! Dumitrescu's logarithmic gain from Ruzsa modelling and quantitative Roth.
The model only has to preserve three-term progressions in the reverse direction.
For comparison, @Genbox's qualitative solution in project PR 1630 uses
triangle removal rather than a quantitative bound for integer progressions. -/

namespace OMA.R_Erdos657_erdos_657_variants_dim_one_lower_R1
open Finset Filter
open scoped Pointwise Classical

/-- Ruzsa modelling on the real line, with polynomial dependence on difference doubling. -/
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℝ) (K : ℝ), 1 ≤ K → 0 < A.card →
    ((A - A).card : ℝ) ≤ K * A.card →
    ∃ (N : ℕ) (B : Finset ℕ) (g : ℕ → ℝ), B ⊆ range N ∧ A.card ≤ 4 * B.card ∧
      (N : ℝ) ≤ C * K ^ 8 * A.card ∧ Set.MapsTo g (B : Set ℕ) (A : Set ℝ) ∧
      Set.InjOn g (B : Set ℕ) ∧
      ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = b + b → g a + g c = g b + g b

/-- A finite quantitative Roth bound. The factor four in the logarithm also covers small intervals. -/
def H2 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (B : Finset ℕ), B ⊆ range N →
    ThreeAPFree (B : Set ℕ) → (B.card : ℝ) * Real.log (4 * (N : ℝ)) ≤ C * N

private theorem diffs (A : Finset ℝ) :
    (A - A).card ≤ 2 * (distinctDistances A + 1) := by
  classical
  let D := insert 0 (distanceSet A)
  let signed : Bool × ℝ → ℝ := fun v => if v.1 then v.2 else -v.2
  have hs : A - A ⊆ (univ ×ˢ D).image signed := by
    intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp ht
    have hab : |x-y| ∈ D := by
      by_cases he : x=y
      · simp [D,he]
      · apply mem_insert_of_mem
        exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,he⟩,Real.dist_eq ..⟩
    rcases le_total y x with h|h
    · exact mem_image.mpr ⟨(true,|x-y|),mem_product.mpr ⟨mem_univ _,hab⟩,
        by simp [signed,abs_of_nonneg (sub_nonneg.mpr h)]⟩
    · exact mem_image.mpr ⟨(false,|x-y|),mem_product.mpr ⟨mem_univ _,hab⟩,
        by simp [signed,abs_of_nonpos (sub_nonpos.mpr h)]⟩
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ (univ ×ˢ D : Finset (Bool × ℝ)).card := card_image_le
    _ = 2*D.card := by simp
    _ ≤ _ := Nat.mul_le_mul_left 2 (card_insert_le _ _)

private theorem no_progression {A : Finset ℝ} (h : (A : Set ℝ).IsIsoscelesFree) :
    ThreeAPFree (A : Set ℝ) := by
  intro a ha b hb c hc he
  by_contra hab
  have hac : a ≠ c := by intro e; apply hab; linarith
  have hbc : b ≠ c := by intro e; apply hab; linarith
  apply h ha hb hc hab hbc hac
  left
  rw [Real.dist_eq, Real.dist_eq, show a - b = b - c by linarith]
end OMA.R_Erdos657_erdos_657_variants_dim_one_lower_R1
end
-- STEP Erdos657.erdos_657.variants.dim_one_lower.R1.H1
example : OMA.R_Erdos657_erdos_657_variants_dim_one_lower_R1.H1 := by
  unfold OMA.R_Erdos657_erdos_657_variants_dim_one_lower_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos657.erdos_657.variants.dim_one_lower.R1.H1
-- STEP Erdos657.erdos_657.variants.dim_one_lower.R1.H2
example : OMA.R_Erdos657_erdos_657_variants_dim_one_lower_R1.H2 := by
  unfold OMA.R_Erdos657_erdos_657_variants_dim_one_lower_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos657.erdos_657.variants.dim_one_lower.R1.H2
-- END Erdos657.erdos_657.variants.dim_one_lower.R1

-- BEGIN Erdos657.erdos_657.variants.higher_dim.R1
section

/-! Equal-length ordered edges split into parallel pairs (translations up to reversal)
and pairs in distinct directions. Subcubic bounds for the two counts suffice. -/

namespace OMA.R_Erdos657_erdos_657_variants_higher_dim_R1

open Filter Finset
open scoped EuclideanGeometry Classical

/-- Equal displacement up to reversal. This part concerns additive energy. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → ∀ t : ℕ, ∃ N : ℕ, ∀ A : Finset (ℝ^k),
  N ≤ A.card → (A : Set (ℝ^k)).IsIsoscelesFree →
    let F := fun d : ℝ => A.offDiag.filter fun e => dist e.1 e.2 = d
    t * (∑ d ∈ distanceSet A, (((F d) ×ˢ (F d)).filter fun p =>
      p.1.1 - p.1.2 = p.2.1 - p.2.2 ∨ p.1.1 - p.1.2 = p.2.2 - p.2.1).card) ≤ A.card ^ 3

/-- Equal lengths in different directions. This part concerns geometric incidences. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ∀ t : ℕ, ∃ N : ℕ, ∀ A : Finset (ℝ^k),
  N ≤ A.card → (A : Set (ℝ^k)).IsIsoscelesFree →
    let F := fun d : ℝ => A.offDiag.filter fun e => dist e.1 e.2 = d
    t * (∑ d ∈ distanceSet A, (((F d) ×ˢ (F d)).filter fun p =>
      ¬ (p.1.1 - p.1.2 = p.2.1 - p.2.2 ∨ p.1.1 - p.1.2 = p.2.2 - p.2.1)).card) ≤ A.card ^ 3

theorem count_bound {k : ℕ} (A : Finset (ℝ^k))
    (P : ((ℝ^k) × (ℝ^k)) × ((ℝ^k) × (ℝ^k)) → Prop) [DecidablePred P] :
    let F := fun d : ℝ => A.offDiag.filter fun e => dist e.1 e.2 = d
    A.offDiag.card ^ 2 ≤ distinctDistances A *
      ((∑ d ∈ distanceSet A, (((F d) ×ˢ (F d)).filter P).card) +
       (∑ d ∈ distanceSet A, (((F d) ×ˢ (F d)).filter fun p => ¬ P p).card)) := by
  intro F
  have hsum : A.offDiag.card = ∑ d ∈ distanceSet A, (F d).card :=
    card_eq_sum_card_image (fun p : (ℝ^k) × (ℝ^k) => dist p.1 p.2) A.offDiag
  rw [hsum]
  apply (sq_sum_le_card_mul_sum_sq (s := distanceSet A)
    (f := fun d => (F d).card)).trans
  apply Nat.mul_le_mul_left
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  rw [card_filter_add_card_filter_not, card_product, pow_two]

private theorem uniform_bound (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    ∃ N : ℕ, ∀ A : Finset (ℝ^k), N ≤ A.card → (A : Set (ℝ^k)).IsIsoscelesFree →
      t * A.card ≤ distinctDistances A := by
  obtain ⟨N₁, hN₁⟩ := h₁ k hk (8*t)
  obtain ⟨N₂, hN₂⟩ := h₂ k hk (8*t)
  refine ⟨max 2 (max N₁ N₂), fun A hn hfree => ?_⟩
  have hn₂ : 2 ≤ A.card := (le_max_left ..).trans hn
  have hN := (le_max_right ..).trans hn
  let F := fun d : ℝ => A.offDiag.filter fun e => dist e.1 e.2 = d
  let P := fun p : ((ℝ^k) × (ℝ^k)) × ((ℝ^k) × (ℝ^k)) =>
    p.1.1 - p.1.2 = p.2.1 - p.2.2 ∨ p.1.1 - p.1.2 = p.2.2 - p.2.1
  let L := ∑ d ∈ distanceSet A, (((F d) ×ˢ (F d)).filter P).card
  let T := ∑ d ∈ distanceSet A, (((F d) ×ˢ (F d)).filter fun p => ¬ P p).card
  let E := L + T
  have hb₁ := hN₁ A ((le_max_left ..).trans hN) hfree
  have hb₂ := hN₂ A ((le_max_right ..).trans hN) hfree
  change 8*t*L ≤ A.card^3 at hb₁
  change 8*t*T ≤ A.card^3 at hb₂
  have hE : 4*t*E ≤ A.card^3 := by change 4*t*(L+T) ≤ _; nlinarith only [hb₁, hb₂]
  have hhalf : A.card ^ 2 ≤ 2 * A.offDiag.card := by
    rw [offDiag_card, pow_two]
    have h := Nat.mul_le_mul_right A.card hn₂
    omega
  have hc : A.offDiag.card^2 ≤ distinctDistances A * E := count_bound A P
  have hfour : A.card ^ 4 ≤ 4 * (distinctDistances A * E) := calc
    A.card ^ 4 = (A.card^2)^2 := by ring
    _ ≤ (2 * A.offDiag.card)^2 := Nat.pow_le_pow_left hhalf _
    _ = 4 * A.offDiag.card^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 hc
  have hprod : t * A.card * A.card^3 ≤ distinctDistances A * A.card^3 := calc
    t * A.card * A.card^3 = t * A.card^4 := by ring
    _ ≤ t * (4 * (distinctDistances A * E)) := Nat.mul_le_mul_left t hfour
    _ = distinctDistances A * (4*t*E) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hE
  exact Nat.le_of_mul_le_mul_right hprod (by positivity)
end OMA.R_Erdos657_erdos_657_variants_higher_dim_R1
end
-- STEP Erdos657.erdos_657.variants.higher_dim.R1.H1
example : OMA.R_Erdos657_erdos_657_variants_higher_dim_R1.H1 := by
  unfold OMA.R_Erdos657_erdos_657_variants_higher_dim_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos657.erdos_657.variants.higher_dim.R1.H1
-- END Erdos657.erdos_657.variants.higher_dim.R1

-- BEGIN Erdos660.erdos_660.R1
section

-- Reduction Erdos660.erdos_660.R1 of Erdős Problem 660
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Reciprocal-Scale Reduction of Erdős Problem 660

Reduces Erdős Problem 660 (`∀ ε > 0, ∀ᶠ n, ∀ P : Finset ℝ³` polyhedron vertices of size `n`,
`(1 - ε) * (n / 2) ≤ distinctDistances P`) into two exact, lossless components:
1. `H1`: **Pure-`ℕ` Reciprocal-Scale & Division-Elimination Bridge** — picks `K = max 1 ⌈1 / ε⌉₊`
   so `1 - ε ≤ (K - 1) / K`, and lifts the pure-`ℕ` inequality
   `(K - 1) * n ≤ 2 * K * distinctDistances P` into `(1 - ε) * (n / 2) ≤ distinctDistances P`.
2. `H2`: **Pure-`ℕ` Polyhedron Distinct-Distances Core** — eliminates `ℝ`, `ε`, division, and
   `Filter.atTop`: for every `K ≥ 1`, there exists `N` such that every `n`-vertex convex polyhedron
   in `ℝ³` with `n ≥ N` satisfies `(K - 1) * n ≤ 2 * K * distinctDistances P`.
-/

namespace OMA.R_Erdos660_erdos_660_R1

open Filter
open scoped EuclideanGeometry Classical

/-- Pure-`ℕ` reciprocal-scale and division-elimination bridge: pure-`ℕ` bounds
`(K - 1) * n ≤ 2 * K * distinctDistances P` for all `K ≥ 1` imply `Erdos660.erdos_660`. -/
def H1 : Prop :=
  (∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P →
    (K - 1) * n ≤ 2 * K * distinctDistances P) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P →
    (1 - ε) * ((n : ℝ) / 2) ≤ (distinctDistances P : ℝ)

/-- Pure-`ℕ` polyhedron distinct-distances core: for every `K ≥ 1`, there exists `N` such that
every `n`-vertex convex polyhedron `P ⊆ ℝ³` with `n ≥ N` satisfies
`(K - 1) * n ≤ 2 * K * distinctDistances P`. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P →
    (K - 1) * n ≤ 2 * K * distinctDistances P
end OMA.R_Erdos660_erdos_660_R1
end
-- STEP Erdos660.erdos_660.R1.H1
example : OMA.R_Erdos660_erdos_660_R1.H1 := by
  unfold OMA.R_Erdos660_erdos_660_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos660.erdos_660.R1.H1
-- END Erdos660.erdos_660.R1

-- BEGIN Erdos661.erdos_661.R1
section

/-!
An approximate squared-distance table suffices if its exceptional entries have
small matching number. The construction step is a rank-constrained matrix
completion problem. The other step is the planar realization of Gram matrices.
Credit: @ubuwaits.
-/

namespace OMA.R_Erdos661_erdos_661_R1

open Filter EuclideanGeometry

/-- Find a positive semidefinite matrix of rank at most two with distinct
represented points. Its cross block may contain entries outside the palette.
No matching of exceptional entries may have more than `n` edges. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let I := Fin (2 * n)
    ∃ (G : Matrix (I ⊕ I) (I ⊕ I) ℝ) (D : Finset ℝ),
      G.PosSemidef ∧ G.rank ≤ 2 ∧
      (D.card : ℝ) ≤ ε * ((n : ℝ) / (Real.log n).sqrt) ∧
      let q (i j : I ⊕ I) := G i i + G j j - 2 * G i j
      (∀ i j, i ≠ j → 0 < q i j) ∧
      ∀ M : Finset (I × I), Set.InjOn Prod.fst (M : Set (I × I)) →
        Set.InjOn Prod.snd (M : Set (I × I)) →
        (∀ e ∈ M, q (.inl e.1) (.inr e.2) ∉ D) → M.card ≤ n

/-- Realize the squared-distance table of a rank-at-most-two Gram matrix
in the Euclidean plane, including the singular and zero-rank cases. -/
def H2 : Prop :=
  ∀ m : ℕ, ∀ G : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ,
    G.PosSemidef → G.rank ≤ 2 →
    ∃ x : (Fin m ⊕ Fin m) → ℝ², ∀ i j,
      dist (x i) (x j) ^ 2 = G i i + G j j - 2 * G i j

lemma clean_rectangle (n : ℕ) (bad : Finset (Fin (2*n) × Fin (2*n)))
    (small : ∀ M ⊆ bad, Set.InjOn Prod.fst (M : Set (Fin (2*n) × Fin (2*n))) →
      Set.InjOn Prod.snd (M : Set (Fin (2*n) × Fin (2*n))) → M.card ≤ n) :
    ∃ R S : Finset (Fin (2*n)), R.card = n ∧ S.card = n ∧
      ∀ i ∈ R, ∀ j ∈ S, (i,j) ∉ bad := by
  classical
  let matchings := bad.powerset.filter fun M : Finset (Fin (2*n) × Fin (2*n)) =>
    Set.InjOn Prod.fst (M : Set (Fin (2*n) × Fin (2*n))) ∧
    Set.InjOn Prod.snd (M : Set (Fin (2*n) × Fin (2*n)))
  have empty_mem : ∅ ∈ matchings := by simp [matchings]
  obtain ⟨M, hM, maximal⟩ := matchings.exists_max_image Finset.card ⟨∅, empty_mem⟩
  obtain ⟨hsub, hrow, hcol⟩ := Finset.mem_filter.mp hM
  have sub := Finset.mem_powerset.mp hsub
  have size := small M sub hrow hcol
  let rows := M.image Prod.fst
  let cols := M.image Prod.snd
  have room (U : Finset (Fin (2*n))) (hU : U.card ≤ n) : n ≤ Uᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨R, hR, rcard⟩ := Finset.exists_subset_card_eq
    (room rows (Finset.card_image_le.trans size))
  obtain ⟨S, hS, scard⟩ := Finset.exists_subset_card_eq
    (room cols (Finset.card_image_le.trans size))
  refine ⟨R, S, rcard, scard, ?_⟩
  intro i hi j hj edge
  have freshRow : i ∉ rows := Finset.mem_compl.mp (hR hi)
  have freshCol : j ∉ cols := Finset.mem_compl.mp (hS hj)
  have newEdge : (i,j) ∉ M := fun h => freshRow (Finset.mem_image_of_mem Prod.fst h)
  have extended : insert (i,j) M ∈ matchings := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset edge sub), ?_, ?_⟩
    · rw [Finset.coe_insert, Set.injOn_insert newEdge]
      exact ⟨hrow, by simpa [rows] using freshRow⟩
    · rw [Finset.coe_insert, Set.injOn_insert newEdge]
      exact ⟨hcol, by simpa [cols] using freshCol⟩
  have contradiction := maximal _ extended
  simp [Finset.card_insert_of_notMem newEdge] at contradiction

lemma bound_of_table {n : ℕ} {D : Finset ℝ} {x : (Fin (2*n) ⊕ Fin (2*n)) → ℝ²}
    (inj : Function.Injective x)
    (small : ∀ M : Finset (Fin (2*n) × Fin (2*n)),
      Set.InjOn Prod.fst (M : Set (Fin (2*n) × Fin (2*n))) → Set.InjOn Prod.snd (M : Set (Fin (2*n) × Fin (2*n))) →
      (∀ e ∈ M, dist (x (.inl e.1)) (x (.inr e.2)) ^ 2 ∉ D) → M.card ≤ n) :
    Erdos661.minimalCrossDistances ℝ² n ≤ D.card := by
  classical
  let bad := Finset.univ.filter fun e : Fin (2*n) × Fin (2*n) =>
    dist (x (.inl e.1)) (x (.inr e.2)) ^ 2 ∉ D
  obtain ⟨R, S, hR, hS, good⟩ := clean_rectangle n bad fun M sub hr hc =>
    small M hr hc fun e he => (Finset.mem_filter.mp (sub he)).2
  let A := R.image (fun i => x (.inl i))
  let B := S.image (fun j => x (.inr j))
  have cardA : A.card = n := (Finset.card_image_of_injective R
    (inj.comp Sum.inl_injective)).trans hR
  have cardB : B.card = n := (Finset.card_image_of_injective S
    (inj.comp Sum.inr_injective)).trans hS
  have sep : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hw
    cases inj eq
  apply (Nat.sInf_le (s := {k | ∃ A B : Finset ℝ²,
    A.card = n ∧ B.card = n ∧ Disjoint A B ∧ (Erdos661.crossDistanceSet A B).card = k})
    ⟨A, B, cardA, cardB, sep, rfl⟩).trans
  apply (Finset.card_le_card (t := D.image Real.sqrt) ?_).trans Finset.card_image_le
  intro d hd
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  have ok : dist (x (.inl i)) (x (.inr j)) ^ 2 ∈ D := by
    by_contra h
    exact good i hi j hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact Finset.mem_image.mpr ⟨_, ok, Real.sqrt_sq dist_nonneg⟩
end OMA.R_Erdos661_erdos_661_R1
end
-- STEP Erdos661.erdos_661.R1.H2
example : OMA.R_Erdos661_erdos_661_R1.H2 := by
  unfold OMA.R_Erdos661_erdos_661_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos661.erdos_661.R1.H2
-- END Erdos661.erdos_661.R1

-- BEGIN Erdos661.erdos_661.R2
section

-- Reduction Erdos661.erdos_661.R2 of Erdős Problem 661
-- Credit: @Oceanswave

/-!
# Dyadic-Scale Reduction of Erdős Problem 661 (Cross Distances in `ℝ²`)

Reduces Erdős Problem 661 (`minimalCrossDistances ℝ² n = o(n / √(log n))`) to dyadic scales
`n = 2 ^ k` via monotonicity and logarithmic envelope scaling:
1. `H1`: **Monotonicity & Dyadic Logarithmic Envelope** — for every `n ≥ 2` with `k = log₂ n + 1`,
   `minimalCrossDistances ℝ² n ≤ minimalCrossDistances ℝ² (2 ^ k)` and
   `2 ^ k / √k ≤ 2 * n / √(log n)`.
2. `H2`: **Dyadic-Scale Sub-Grid Cross-Distance Configurations** — for every `ε > 0`, eventually
   every power of two `2 ^ k` admits disjoint `2 ^ k`-point sets `A, B ⊆ ℝ²` with at most
   `ε * (2 ^ k / √k)` cross distances.
-/

namespace OMA.R_Erdos661_erdos_661_R2

open Filter Asymptotics EuclideanGeometry
open scoped Classical

/-- Monotonicity of `minimalCrossDistances ℝ²` and the dyadic logarithmic envelope bound
`2 ^ k / √k ≤ 2 * n / √(log n)` for `k = Nat.log 2 n + 1` (`n ≥ 2`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let k := Nat.log 2 n + 1
    Erdos661.minimalCrossDistances ℝ² n ≤ Erdos661.minimalCrossDistances ℝ² (2 ^ k) ∧
    (2 ^ k : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * (n : ℝ) / Real.sqrt (Real.log (n : ℝ))

/-- Dyadic-scale sub-grid cross-distance configurations: for every `ε > 0`, all sufficiently large
`k` admit disjoint sets `A, B ⊆ ℝ²` of size `2 ^ k` with at most `ε * (2 ^ k / √k)` distinct
cross distances. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ A B : Finset ℝ², A.card = 2 ^ k ∧ B.card = 2 ^ k ∧ Disjoint A B ∧
      ((Erdos661.crossDistanceSet A B).card : ℝ) ≤ ε * ((2 ^ k : ℝ) / Real.sqrt (k : ℝ))
end OMA.R_Erdos661_erdos_661_R2
end
-- STEP Erdos661.erdos_661.R2.H1
example : OMA.R_Erdos661_erdos_661_R2.H1 := by
  unfold OMA.R_Erdos661_erdos_661_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos661.erdos_661.R2.H1
-- END Erdos661.erdos_661.R2

-- BEGIN Erdos667.erdos_667.variants.ramsey_bounds.R1
section

/-!
# Finite graph estimates for the Ramsey bounds of Erdős Problem 667

Credit: @DarkWingMcQuack.
-/

namespace OMA.R_Erdos667_erdos_667_variants_ramsey_bounds_R1

open Erdos667 Filter Real SimpleGraph

/-- Every sufficiently large locally dense graph contains a clique of the lower-bound size. -/
def H1 : Prop :=
  ∀ p : ℕ, 3 ≤ p → ∀ a : ℝ, a < 1 / ((p : ℝ) - 1) →
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, m ≤ n ∧ (n : ℝ) ^ a ≤ (m : ℝ) ∧
      ∀ G : SimpleGraph (Fin n), LocallyDense p 1 G → ¬ G.CliqueFree m

/-- Arbitrarily large locally dense graphs exist with clique number at most the upper-bound
size. -/
def H2 : Prop :=
  ∀ p : ℕ, 3 ≤ p → ∀ b : ℝ, 2 / ((p : ℝ) + 1) < b →
    ∃ᶠ n : ℕ in atTop, ∃ (m : ℕ) (G : SimpleGraph (Fin n)),
      (m : ℝ) ≤ (n : ℝ) ^ b ∧ LocallyDense p 1 G ∧ G.CliqueFree (m + 1)

lemma one_le_H (p : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ H p 1 n := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  unfold H
  refine Nat.le_findGreatest hn ?_
  intro G _
  rw [cliqueFree_one]
  exact not_isEmpty_of_nonempty _

lemma H_le_of_cliqueFree {p n m : ℕ} {G : SimpleGraph (Fin n)}
    (hDense : LocallyDense p 1 G) (hFree : G.CliqueFree (m + 1)) : H p 1 n ≤ m := by
  classical
  have hSpec : ∀ G' : SimpleGraph (Fin n), LocallyDense p 1 G' →
      ¬ G'.CliqueFree (H p 1 n) := by
    unfold H
    apply Nat.findGreatest_spec (P := fun k ↦
      ∀ G' : SimpleGraph (Fin n), LocallyDense p 1 G' → ¬ G'.CliqueFree k)
      (m := 0) (Nat.zero_le n)
    simp
  by_contra! h
  exact hSpec G hDense (hFree.mono (by omega))
end OMA.R_Erdos667_erdos_667_variants_ramsey_bounds_R1
end
-- STEP Erdos667.erdos_667.variants.ramsey_bounds.R1.H1
example : OMA.R_Erdos667_erdos_667_variants_ramsey_bounds_R1.H1 := by
  unfold OMA.R_Erdos667_erdos_667_variants_ramsey_bounds_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos667.erdos_667.variants.ramsey_bounds.R1.H1
-- STEP Erdos667.erdos_667.variants.ramsey_bounds.R1.H2
example : OMA.R_Erdos667_erdos_667_variants_ramsey_bounds_R1.H2 := by
  unfold OMA.R_Erdos667_erdos_667_variants_ramsey_bounds_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos667.erdos_667.variants.ramsey_bounds.R1.H2
-- END Erdos667.erdos_667.variants.ramsey_bounds.R1

-- BEGIN Erdos667.erdos_667.variants.ramsey_bounds.R1.H2.R1
section

/-! # A finite Ramsey graph criterion and its parameters -/
-- Credit: @steveDOTdigital
namespace OMA.R_Erdos667_erdos_667_variants_ramsey_bounds_R1_H2_R1
open Erdos667 Filter

-- B is the reciprocal probability of a red edge. The first estimate controls red p-cliques
-- touching any given edge. The second makes blue m-cliques sufficiently rare.
def H1 : Prop := ∀ p n B m : ℕ, (3 ≤ p ∧ p ≤ n ∧ 2 ≤ B ∧ 3 ≤ m ∧ m ≤ n ∧
  64*p^2*n^(p-2) ≤ B^(p.choose 2-1) ∧
  32*(B : ℝ)*(Real.log n+1) ≤ m) →
  ∃ G : SimpleGraph (Fin n), LocallyDense p 1 G ∧ G.CliqueFree (m+1)

-- A strict exponent gap permits integer powers for n, B and m.
def H2 : Prop := ∀ p : ℕ, 3 ≤ p → ∀ b : ℝ, 2/((p : ℝ)+1) < b →
  ∃ᶠ n : ℕ in atTop, ∃ B m : ℕ, (3 ≤ p ∧ p ≤ n ∧ 2 ≤ B ∧ 3 ≤ m ∧ m ≤ n ∧
  64*p^2*n^(p-2) ≤ B^(p.choose 2-1) ∧
  32*(B : ℝ)*(Real.log n+1) ≤ m) ∧ (m : ℝ) ≤ (n : ℝ)^b
end OMA.R_Erdos667_erdos_667_variants_ramsey_bounds_R1_H2_R1
end
-- STEP Erdos667.erdos_667.variants.ramsey_bounds.R1.H2.R1.H1
example : OMA.R_Erdos667_erdos_667_variants_ramsey_bounds_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos667_erdos_667_variants_ramsey_bounds_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos667.erdos_667.variants.ramsey_bounds.R1.H2.R1.H1
-- STEP Erdos667.erdos_667.variants.ramsey_bounds.R1.H2.R1.H2
example : OMA.R_Erdos667_erdos_667_variants_ramsey_bounds_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos667_erdos_667_variants_ramsey_bounds_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos667.erdos_667.variants.ramsey_bounds.R1.H2.R1.H2
-- END Erdos667.erdos_667.variants.ramsey_bounds.R1.H2.R1

-- BEGIN Erdos668.erdos_668.parts.i.R1
section

-- Reduction Erdos668.erdos_668.parts.i.R1 of Erdős Problem 668 (part i)
-- Credit: @Oceanswave

/-!
# `sSup` & `Sym2`-Free Ordered-Pair Maximality Reduction of Erdős Problem 668 (part i)

Reduces Erdős Problem 668 part (i)
(`∀ m, ∀ᶠ n, ∃ A : Fin m → Finset ℝ², (∀ i, |A i| = n ∧ unitDistNum (A i) = maxUnitDistances n) ∧ pairwise incongruent`)
into two exact, lossless components:
1. `H1`: **`Sym2` 2-to-1 Fiber Identity & `maxUnitDistances` `sSup`-Elimination Bridge** — proves the
   exact double-counting identity `(s.offDiag.filter (fun p => dist p.1 p.2 = 1)).card = 2 * unitDistNum s`
   by explicit 2-element fibers over `s.sym2`, and eliminates `maxUnitDistances` (`sSup`) via
   `IsGreatest.csSup_eq` so universal ordered-pair maximality implies `unitDistNum (A i) = maxUnitDistances n`.
2. `H2`: **Origin-Anchored Ordered-Pair Maximality Core** — eliminates `maxUnitDistances` (`sSup`),
   `unitDistNum`, and `Sym2`/`Quot.out` completely, while anchoring each configuration at the origin
   (`0 ∈ A i`): for every `m`, eventually there exist `m` pairwise incongruent `n`-point sets
   `A i ⊂ ℝ²` with `0 ∈ A i` maximizing `(B.offDiag.filter (fun p => dist p.1 p.2 = 1)).card` over
   all `n`-point sets `B : Finset ℝ²`.
-/

namespace OMA.R_Erdos668_erdos_668_parts_i_R1

open Filter Erdos90
open scoped EuclideanGeometry Classical

/-- `Sym2` 2-to-1 fiber identity and `maxUnitDistances` `sSup`-elimination bridge: origin-anchored
ordered-pair maximality implies `Erdos668.erdos_668.parts.i`. -/
def H1 : Prop :=
  (∀ m : ℕ, ∀ᶠ n in atTop, ∃ A : Fin m → Finset ℝ²,
    (∀ i, (A i).card = n ∧ (0 : ℝ²) ∈ A i ∧
      ∀ B : Finset ℝ², B.card = n →
        (B.offDiag.filter (fun p => dist p.1 p.2 = 1)).card ≤
          ((A i).offDiag.filter (fun p => dist p.1 p.2 = 1)).card) ∧
    ∀ i j, i ≠ j → ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' (A i : Set ℝ²) = (A j : Set ℝ²)) →
  ∀ m : ℕ, ∀ᶠ n in atTop, ∃ A : Fin m → Finset ℝ²,
    (∀ i, (A i).card = n ∧ unitDistNum (A i) = maxUnitDistances n) ∧
    ∀ i j, i ≠ j → ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' (A i : Set ℝ²) = (A j : Set ℝ²)

/-- Origin-anchored ordered-pair maximality core: for every `m`, eventually there exist `m`
pairwise incongruent `n`-point sets `A i ⊂ ℝ²` with `0 ∈ A i` maximizing the number of ordered
unit-distance pairs in `offDiag`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∀ᶠ n in atTop, ∃ A : Fin m → Finset ℝ²,
    (∀ i, (A i).card = n ∧ (0 : ℝ²) ∈ A i ∧
      ∀ B : Finset ℝ², B.card = n →
        (B.offDiag.filter (fun p => dist p.1 p.2 = 1)).card ≤
          ((A i).offDiag.filter (fun p => dist p.1 p.2 = 1)).card) ∧
    ∀ i j, i ≠ j → ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' (A i : Set ℝ²) = (A j : Set ℝ²)
end OMA.R_Erdos668_erdos_668_parts_i_R1
end
-- STEP Erdos668.erdos_668.parts.i.R1.H1
example : OMA.R_Erdos668_erdos_668_parts_i_R1.H1 := by
  unfold OMA.R_Erdos668_erdos_668_parts_i_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos668.erdos_668.parts.i.R1.H1
-- END Erdos668.erdos_668.parts.i.R1

-- BEGIN Erdos670.erdos_670.R1
section

-- Reduction Erdos670.erdos_670.R1 of Erdős Problem 670
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Origin-anchored tuple and diameter-free reduction of Erdős Problem 670

For any finite set `A ⊆ ℝ^d` of `n ≥ 1` points with pairwise distances differing by at least `1`:
1. Enumerating `A` as an injective tuple `f : Fin n → EuclideanSpace ℝ (Fin d)` and translating by
   `-f 0` anchors `f 0 = 0` while preserving all pairwise distances.
2. Comparing ordered index pairs `(i, j)` with `i < j` eliminates `Sym2` and `HasSeparatedDistances`.
3. Discretizing `ε > 0` to `1 / k` (`k ≥ 1`) and exhibiting a pair `(i, j)` with
   `(k - 1) * n ^ 2 ≤ k * dist (f i) (f j)` eliminates `Metric.diam` and `Filter.atTop` losslessly.
-/

namespace OMA.R_Erdos670_erdos_670_R1

open Filter

/-- Bridge: translation-anchored enumeration and `Metric.dist_le_diam_of_mem` reduce
`Erdos670.erdos_670` to an origin-anchored tuple formulation without `Finset`, `Sym2`, or `diam`. -/
def H1 : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (hn1 : 1 ≤ n),
    ∀ f : Fin n → EuclideanSpace ℝ (Fin d),
      f ⟨0, by omega⟩ = 0 →
      (∀ i j u v : Fin n, i < j → u < v → (i, j) ≠ (u, v) →
        1 ≤ |dist (f i) (f j) - dist (f u) (f v)|) →
      ∃ i j : Fin n, ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤ (k : ℝ) * dist (f i) (f j)) →
  ∀ d : ℕ, 1 ≤ d → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n → Erdos670.HasSeparatedDistances A →
      (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d)))

/-- Open core: for every dimension `d ≥ 1` and `k ≥ 1`, for all large `n`, every origin-anchored
configuration `f : Fin n → EuclideanSpace ℝ (Fin d)` (`f 0 = 0`) whose unordered pairwise distances
differ by at least `1` contains a pair `(i, j)` with `(k - 1) * n ^ 2 ≤ k * dist (f i) (f j)`. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (hn1 : 1 ≤ n),
    ∀ f : Fin n → EuclideanSpace ℝ (Fin d),
      f ⟨0, by omega⟩ = 0 →
      (∀ i j u v : Fin n, i < j → u < v → (i, j) ≠ (u, v) →
        1 ≤ |dist (f i) (f j) - dist (f u) (f v)|) →
      ∃ i j : Fin n, ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤ (k : ℝ) * dist (f i) (f j)
end OMA.R_Erdos670_erdos_670_R1
end
-- STEP Erdos670.erdos_670.R1.H1
example : OMA.R_Erdos670_erdos_670_R1.H1 := by
  unfold OMA.R_Erdos670_erdos_670_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos670.erdos_670.R1.H1
-- END Erdos670.erdos_670.R1

-- BEGIN Erdos672.erdos_672.variants.oblath.R1
section

-- Reduction Erdos672.erdos_672.variants.oblath.R1 of Erdős Problem 672 — oblath
-- Credit: @Andyi955
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a conjunction of four independent arithmetic statements, one per
-- (length, exponent) pair, so each conjunct is its own attackable step.

namespace OMA.R_Erdos672_erdos_672_variants_oblath_R1

/-- The `k = 5`, `l = 2` case: the product of a 5-term arithmetic progression with coprime
first term and difference is never a square. -/
def H1 : Prop := Erdos672.Erdos672With 5 2

/-- The `k = 3`, `l = 3` case: the product of a 3-term arithmetic progression with coprime
first term and difference is never a cube. -/
def H2 : Prop := Erdos672.Erdos672With 3 3

/-- The `k = 3`, `l = 4` case: the product of a 3-term arithmetic progression with coprime
first term and difference is never a fourth power. -/
def H3 : Prop := Erdos672.Erdos672With 3 4

/-- The `k = 3`, `l = 5` case: the product of a 3-term arithmetic progression with coprime
first term and difference is never a fifth power. -/
def H4 : Prop := Erdos672.Erdos672With 3 5
end OMA.R_Erdos672_erdos_672_variants_oblath_R1
end
-- STEP Erdos672.erdos_672.variants.oblath.R1.H1
example : OMA.R_Erdos672_erdos_672_variants_oblath_R1.H1 := by
  unfold OMA.R_Erdos672_erdos_672_variants_oblath_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos672.erdos_672.variants.oblath.R1.H1
-- STEP Erdos672.erdos_672.variants.oblath.R1.H2
example : OMA.R_Erdos672_erdos_672_variants_oblath_R1.H2 := by
  unfold OMA.R_Erdos672_erdos_672_variants_oblath_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos672.erdos_672.variants.oblath.R1.H2
-- STEP Erdos672.erdos_672.variants.oblath.R1.H3
example : OMA.R_Erdos672_erdos_672_variants_oblath_R1.H3 := by
  unfold OMA.R_Erdos672_erdos_672_variants_oblath_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos672.erdos_672.variants.oblath.R1.H3
-- STEP Erdos672.erdos_672.variants.oblath.R1.H4
example : OMA.R_Erdos672_erdos_672_variants_oblath_R1.H4 := by
  unfold OMA.R_Erdos672_erdos_672_variants_oblath_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos672.erdos_672.variants.oblath.R1.H4
-- END Erdos672.erdos_672.variants.oblath.R1

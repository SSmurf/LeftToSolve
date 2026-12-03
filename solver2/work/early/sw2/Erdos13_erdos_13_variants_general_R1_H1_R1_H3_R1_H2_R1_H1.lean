import Mathlib
import FormalConjectures.ErdosProblems.«13»
set_option maxHeartbeats 200000

section

/-!
# A dense terminal interval for Erdős Problem 13

Write the upper endpoint as (r + 1)m and call its last m integers T.
If T has h holes and (2r + 3)h + r + 2 ≤ m, the exact bound is m.
The two remaining steps treat different densities on T. Both only concern
sets for which deleting any final segment of whole blocks costs more than
one element per block. This restriction follows by strong induction on m.
-/

-- Credit: @jenil-bodhani

namespace OMA.R_Erdos13_erdos_13_variants_general_R1

open Finset

/-- Find a forbidden sum when at most half of the terminal interval T is occupied. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r + 1) * m) → m + K < A.card →
    (∀ j < m, m - j < (A.filter fun a => (r + 1) * j < a).card) →
    2 * (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

/-- Find a forbidden sum when more than half of T is occupied and too many
holes remain for the interval argument. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r + 1) * m) → m + K < A.card →
    (∀ j < m, m - j < (A.filter fun a => (r + 1) * j < a).card) →
    m < 2 * (Ioc (r * m) ((r + 1) * m) ∩ A).card →
    m < (2 * r + 3) * (Ioc (r * m) ((r + 1) * m) \ A).card + (r + 2) →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

/-- At most h missing integers leave a central interval of two-term sums.
Reflection in s/2 sends each unsuccessful first summand to a hole. -/
lemma pair_of_few_holes (B : Finset ℕ) {L U h s : ℕ}
    (holes : (Icc L U \ B).card ≤ h) (hsL : 2 * (L + h) ≤ s)
    (hsU : s + 2 * h ≤ 2 * U) :
    ∃ x ∈ B, ∃ y ∈ B, x + y = s := by
  classical
  let D := Icc L U \ B
  let J := Icc (s / 2 - h) (s / 2 + h)
  by_contra hn
  have sub : J ⊆ D ∪ D.image (fun y => s - y) := by
    intro x hx
    have hx' := mem_Icc.mp hx
    have hxI : x ∈ Icc L U := mem_Icc.mpr ⟨by omega, by omega⟩
    have hyI : s - x ∈ Icc L U := mem_Icc.mpr ⟨by omega, by omega⟩
    by_cases hb : x ∈ B
    · have hy : s - x ∉ B := fun hy => hn ⟨x, hb, s - x, hy, by omega⟩
      exact mem_union_right _ (mem_image.mpr
        ⟨s - x, mem_sdiff.mpr ⟨hyI, hy⟩, by omega⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hxI, hb⟩)
  have sizeJ : J.card = 2 * h + 1 := by
    dsimp [J]
    rw [Nat.card_Icc]
    omega
  have imageBound : (D.image (fun y => s - y)).card ≤ D.card := card_image_le
  have sizeBound := (card_le_card sub).trans (card_union_le _ _)
  change D.card ≤ h at holes
  omega

/-- Consecutive translates of the interval of pair sums overlap. Extending
by either endpoint witness gives every sum in the stated central interval. -/
lemma sums_of_few_holes (B : Finset ℕ) {L U h r : ℕ}
    (sub : B ⊆ Icc L U) (holes : (Icc L U \ B).card ≤ h)
    (room : L + 4 * h ≤ U) (hr : 2 ≤ r) :
    ∀ s : ℕ, r * (L + h) ≤ s → s ≤ r * (U - h) →
      ∃ b : Fin r → ℕ, (∀ i, b i ∈ B) ∧ ∑ i, b i = s := by
  let l := L + h
  let u := U - h
  have hu : u + h = U := by dsimp [u]; omega
  have hlu : l ≤ u := by dsimp [l, u]; omega
  have base (s : ℕ) (hsl : 2 * l ≤ s) (hsu : s ≤ 2 * u) :=
    pair_of_few_holes B holes hsl (by omega : s + 2 * h ≤ 2 * U)
  obtain ⟨x, hx, y, hy, hxy⟩ := base (2 * l) le_rfl (by omega)
  obtain ⟨v, hv, w, hw, hvw⟩ := base (2 * u) (by omega) le_rfl
  have existsLo : ∃ lo ∈ B, lo ≤ l := by
    by_cases hx' : x ≤ l
    · exact ⟨x, hx, hx'⟩
    · exact ⟨y, hy, by omega⟩
  have existsHi : ∃ hi ∈ B, u ≤ hi := by
    by_cases hv' : u ≤ v
    · exact ⟨v, hv, hv'⟩
    · exact ⟨w, hw, by omega⟩
  obtain ⟨lo, hlo, hlo'⟩ := existsLo
  obtain ⟨hi, hhi, hhi'⟩ := existsHi
  have hLoL := (mem_Icc.mp (sub hlo)).1
  have hHiU := (mem_Icc.mp (sub hhi)).2
  have hover : 2 * l + hi ≤ 2 * u + lo := by dsimp [l, u]; omega
  have rep (j : ℕ) : ∀ s, (j + 2) * l ≤ s → s ≤ (j + 2) * u →
      ∃ b : Fin (j + 2) → ℕ, (∀ i, b i ∈ B) ∧ ∑ i, b i = s := by
    induction j with
    | zero =>
      intro s hsl hsu
      obtain ⟨p, hp, q, hq, hpq⟩ := base s hsl hsu
      exact ⟨![p, q], by simpa [Fin.forall_fin_two] using And.intro hp hq,
        by simpa [Fin.sum_univ_two] using hpq⟩
    | succ j ih =>
      intro s hsl hsu
      have overlap : (j + 2) * l + hi ≤ (j + 2) * u + lo := by
        simpa only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          Nat.add_le_add (Nat.mul_le_mul_left j hlu) hover
      have ext : ∃ c ∈ B, (j + 2) * l + c ≤ s ∧ s ≤ (j + 2) * u + c := by
        have hl' : (j + 2) * l + l ≤ s := by rwa [← Nat.succ_mul]
        have hu' : s ≤ (j + 2) * u + u := by rwa [← Nat.succ_mul]
        by_cases hl : s ≤ (j + 2) * u + lo
        · exact ⟨lo, hlo, by omega, hl⟩
        · exact ⟨hi, hhi, by omega, by omega⟩
      obtain ⟨c, hc, hcsL, hcsU⟩ := ext
      obtain ⟨f, hf, hsum⟩ := ih (s - c) (by omega) (by omega)
      refine ⟨Fin.cons c f, ?_, ?_⟩
      · exact Fin.forall_fin_succ.mpr ⟨by simpa, by simpa using hf⟩
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum]
        omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hr
  rw [show r = j + 2 by omega]
  exact rep j

/-- A multiple exists either by rounding down the upper endpoint or by using
the prescribed multiplier k. -/
lemma multiple_in_interval {L U k a : ℕ} (ha : 0 < a) (hLU : L ≤ U)
    (overlap : L ≤ k * (U - L)) (top : k * a ≤ U) :
    ∃ s, L ≤ s ∧ s ≤ U ∧ a ∣ s := by
  by_cases hsmall : a ≤ U - L
  · have rem := Nat.mod_lt U ha
    have div := Nat.mod_add_div U a
    exact ⟨a * (U / a), by omega, by omega, dvd_mul_right _ _⟩
  · exact ⟨k * a, overlap.trans (Nat.mul_le_mul_left _ (by omega)), top, dvd_mul_left _ _⟩

/-- With few holes in the top interval, every admissible set satisfies the
sharp upper bound. Each lower element must lie among the last h integers
below that interval, so the h holes pay for all of them. -/
lemma dense_top_block {r m : ℕ} (hr : 2 ≤ r) (A : Finset ℕ)
    (sub : A ⊆ Icc 1 ((r + 1) * m))
    (free : ∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) →
      ¬ a ∣ ∑ i, b i)
    (dense : (2 * r + 3) * (Ioc (r * m) ((r + 1) * m) \ A).card + (r + 2) ≤ m) :
    A.card ≤ m := by
  classical
  let L := r * m + 1
  let U := (r + 1) * m
  let T := Icc L U
  let B := T ∩ A
  let h := (T \ A).card
  have hT : T = Ioc (r * m) ((r + 1) * m) := by
    apply Finset.ext
    intro a
    change a ∈ Icc (r * m + 1) U ↔ a ∈ Ioc (r * m) U
    rw [mem_Icc, mem_Ioc]
    rfl
  rw [← hT] at dense
  change (2 * r + 3) * h + (r + 2) ≤ m at dense
  have h4 : 4 * h + 1 ≤ m := by
    have := Nat.mul_le_mul_right h (show 4 ≤ 2 * r + 3 by omega)
    omega
  have hU : U = r * m + m := by dsimp [U]; ring
  have room : L + 4 * h ≤ U := by dsimp [L]; omega
  have hRm : h ≤ r * m := by
    have := Nat.mul_le_mul_right m (show 1 ≤ r by omega)
    omega
  let l := L + h
  let u := U - h
  have hu : u + h = U := by dsimp [u]; omega
  have hlu : l ≤ u := by dsimp [l]; omega
  have width : (u - l) + 1 + 2 * h = m := by dsimp [l, L] at *; omega
  have gap : l ≤ (r + 1) * (u - l) := by
    have eq := congrArg (fun k : ℕ => (r + 1) * k) width
    change r * m + 1 + h ≤ _
    nlinarith only [eq, dense]
  have overlap : r * l ≤ (r + 1) * (r * u - r * l) := by
    rw [← Nat.mul_sub]
    calc r * l ≤ r * ((r + 1) * (u - l)) := Nat.mul_le_mul_left _ gap
         _ = _ := by ring
  have holes : (Icc L U \ B).card ≤ h := by
    apply card_le_card
    intro x hx
    obtain ⟨hI, hB⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hI, fun hA => hB (mem_inter.mpr ⟨hI, hA⟩)⟩
  have above (a) (ha : a ∈ A) : r * m - h < a := by
    by_contra! low
    have ha' : a + h ≤ r * m := by omega
    have top : (r + 1) * a ≤ r * u := by
      have ineq := Nat.mul_le_mul_left (r + 1) ha'
      have eq := congrArg (fun k : ℕ => r * k) hu
      change r * (u + h) = r * ((r + 1) * m) at eq
      nlinarith only [ineq, eq, Nat.zero_le h]
    have hpos := (mem_Icc.mp (sub ha)).1
    obtain ⟨s, hsL, hsU, hdvd⟩ := multiple_in_interval hpos
      (Nat.mul_le_mul_left r hlu) overlap top
    obtain ⟨b, hb, heq⟩ := sums_of_few_holes B (inter_subset_left (s₂ := A))
      holes room hr s hsL hsU
    apply free a ha b (fun i => (mem_inter.mp (hb i)).2) _ (heq ▸ hdvd)
    intro i
    have hbi := (mem_Icc.mp (mem_inter.mp (hb i)).1).1
    change r * m + 1 ≤ b i at hbi
    omega
  have bound : A ∪ (T \ A) ⊆ Icc (r * m - h + 1) U := by
    intro x hx
    rcases mem_union.mp hx with ha | hh
    · exact mem_Icc.mpr ⟨above x ha, (mem_Icc.mp (sub ha)).2⟩
    · have hi := mem_Icc.mp (mem_sdiff.mp hh).1
      change r * m + 1 ≤ x ∧ x ≤ U at hi
      exact mem_Icc.mpr ⟨by omega, hi.2⟩
  have hc := card_le_card bound
  rw [card_union_of_disjoint disjoint_sdiff, Nat.card_Icc] at hc
  change A.card + h ≤ U + 1 - (r * m - h + 1) at hc
  omega

/-- For one summand, the odd part indexes disjoint chains of powers of two.
There are m possible odd parts in the interval from 1 to 2m. -/
lemma one_summand {m : ℕ} (A : Finset ℕ) (sub : A ⊆ Icc 1 (2 * m))
    (free : ∀ a ∈ A, ∀ b : Fin 1 → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) →
      ¬ a ∣ ∑ i, b i) : A.card ≤ m := by
  classical
  have fact (a : ℕ) : ∃ k j : ℕ, a = 0 ∨ a = 2 ^ k * (2 * j + 1) := by
    by_cases hz : a = 0
    · exact ⟨0, 0, Or.inl hz⟩
    · obtain ⟨k, t, ⟨j, hj⟩, ht⟩ := Nat.exists_eq_two_pow_mul_odd hz
      exact ⟨k, j, Or.inr (by simpa [hj] using ht)⟩
  choose k j hkj using fact
  have eqn (a) (ha : a ∈ A) : a = 2 ^ (k a) * (2 * j a + 1) :=
    (hkj a).resolve_left (by have := (mem_Icc.mp (sub ha)).1; omega)
  have primitive (a) (ha : a ∈ A) (b) (hb : b ∈ A) (hd : a ∣ b) : a = b := by
    have hab := Nat.le_of_dvd ((mem_Icc.mp (sub hb)).1) hd
    by_contra h
    exact free a ha (fun _ => b) (fun _ => hb) (fun _ => by omega) (by simpa using hd)
  have comp (a) (ha : a ∈ A) (b) (hb : b ∈ A) (hj : j a = j b) (hk : k a ≤ k b) : a = b := by
    apply primitive a ha b hb
    conv_lhs => rw [eqn a ha]
    conv_rhs => rw [eqn b hb]
    rw [hj]
    exact mul_dvd_mul_right (pow_dvd_pow 2 hk) _
  have hc : A.card ≤ (range m).card := by
    apply card_le_card_of_injOn j
    · intro a ha
      have h2 : 0 < 2 ^ k a := by positivity
      have hb := (mem_Icc.mp (sub ha)).2
      have he := eqn a ha
      apply mem_range.mpr
      have := Nat.mul_le_mul_right (2 * j a + 1) (show 1 ≤ 2 ^ k a by omega)
      omega
    · intro a ha b hb hj
      rcases le_total (k a) (k b) with hk | hk
      · exact comp a ha b hb hj hk
      · exact (comp b hb a ha hj.symm hk).symm
  simpa using hc
end OMA.R_Erdos13_erdos_13_variants_general_R1
end

section

/-! # Erdős 13, the sparse terminal interval

At arity two the required estimate follows from Bedert's theorem. At
higher arities an unbounded excess forces a positive proportion of
small elements, of even elements, and of multiples of three. These three
groups can overlap. The density constraints come from estimates for the
subsets obtained by removing each of those groups. -/

-- Credit: @jenil-bodhani

namespace OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1

open Finset

/-- The two-summand case, without a terminal-density assumption. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 (3*m) → m+K < A.card →
    ∃ a ∈ A, ∃ b : Fin 2 → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

/-- Necessary density conditions on a sparse admissible set with large excess. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r+1)*m) → m+K < A.card →
    2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m ∧
    m < (24*r*r*(r+1)+1)*(A.filter (fun a => r*a < (r+1)*m)).card ∧
    m < (3*r+4)*(A.filter (fun a => 3 ∣ a)).card ∧
    m < (r+2)*(A.filter (fun a => 2 ∣ a)).card

/-- The remaining configurations have many small divisors, even elements,
and multiples of three, while every terminal group of blocks has excess. -/
def H3 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r+1)*m) → m+K < A.card →
    (∀ j < m, m-j < (A.filter fun a => (r+1)*j < a).card) →
    2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m →
    m < (24*r*r*(r+1)+1)*(A.filter (fun a => r*a < (r+1)*m)).card →
    m < (3*r+4)*(A.filter (fun a => 3 ∣ a)).card →
    m < (r+2)*(A.filter (fun a => 2 ∣ a)).card →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i
end OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1
end

section

-- Reduction Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1 of step Erdos13.erdos_13.variants.general.R1.H1.R1.H3
-- Credit: @jenil-bodhani

namespace OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1

open Finset

/-- The general bound above an explicit arity cutoff. -/
def H1 : Prop :=
  ∀ r : ℕ, 2^(2^102 : ℕ) ≤ r → ∃ C : ℝ, ∀ (N : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 N →
    (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    (A.card : ℝ) ≤ (N : ℝ)/((r : ℝ)+1)+C

/-- The sparse case at the remaining finitely many arities. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r < 2^(2^102 : ℕ) → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r+1)*m) → m+K < A.card →
    (∀ j < m, m-j < (A.filter fun a => (r+1)*j < a).card) →
    2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m →
    m < (24*r*r*(r+1)+1)*(A.filter (fun a => r*a < (r+1)*m)).card →
    m < (3*r+4)*(A.filter (fun a => 3 ∣ a)).card →
    m < (r+2)*(A.filter (fun a => 2 ∣ a)).card →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i
end OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1
end

section

-- Reduction Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2.R1 of step Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H2
-- Credit: @jenil-bodhani

namespace OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1

open Finset
open scoped Classical

/-- An explicit intermediate range contains a positive proportion of every large sparse ternary set. -/
def H1 : Prop :=
  ∃ V C : ℕ, 0 < V ∧ ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 (4*m) →
    (∀ a ∈ A, ∀ b : Fin 3 → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    m ≤ A.card → 2*(Ioc (3*m) (4*m) ∩ A).card ≤ m →
    m ≤ V*(A.filter (fun a => 4*m < 377916808*a ∧ (5*a ≤ 4*m ∨ (217*a < 200*m ∧ 5 ∣ a)))).card+C

/-- At every arity from four onward a positive proportion lies below the indicated support cutoff. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ V C : ℕ, 0 < V ∧ ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 ((r+1)*m) →
    (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    m ≤ A.card → 2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    m ≤ V*(A.filter (fun a => if 11 ≤ r then (r+2)*a ≤ (r+1)*m else ((4*r-1)*(r+1)+1)*a ≤ (4*r-1)*((r+1)*m))).card+C

/-- The remaining witness problem with a positive proportion of pivots in the necessary range. -/
def H3 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r < 2^(2^102 : ℕ) → ∀ V C : ℕ, 0 < V → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r+1)*m) → m+K < A.card →
    (∀ j < m, m-j < (A.filter fun a => (r+1)*j < a).card) →
    2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m →
    m < (24*r*r*(r+1)+1)*(A.filter (fun a => r*a < (r+1)*m)).card →
    m < (3*r+4)*(A.filter (fun a => 3 ∣ a)).card →
    m < (r+2)*(A.filter (fun a => 2 ∣ a)).card →
    m ≤ V*(A.filter (fun a => if r=3 then 4*m < 377916808*a ∧ (5*a ≤ 4*m ∨ (217*a < 200*m ∧ 5 ∣ a))
      else if 11 ≤ r then (r+2)*a ≤ (r+1)*m else ((4*r-1)*(r+1)+1)*a ≤ (4*r-1)*((r+1)*m))).card+C →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i
end OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1
end

-- CAND 0
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by decide
-- CAND 1
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by aesop
-- CAND 2
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by rfl
-- CAND 3
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by omega
-- CAND 4
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by simp_all
-- CAND 5
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intros;rfl
-- CAND 6
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intros;omega
-- CAND 7
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by positivity
-- CAND 8
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intros;simp_all
-- CAND 9
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intros;positivity
-- CAND 10
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by norm_num[*] at*
-- CAND 11
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intros;norm_num[*] at*
-- CAND 12
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intro;decide
-- CAND 13
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intro;aesop
-- CAND 14
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intro;rfl
-- CAND 15
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intro;omega
-- CAND 16
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intro;simp_all
-- CAND 17
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intro;intros;rfl
-- CAND 18
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intro;intros;omega
-- CAND 19
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intro;positivity
-- CAND 20
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intro;intros;simp_all
-- CAND 21
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intro;intros;positivity
-- CAND 22
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intro;norm_num[*] at*
-- CAND 23
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by intro;intros;norm_num[*] at*
-- CAND 24
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;decide
-- CAND 25
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;aesop
-- CAND 26
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;rfl
-- CAND 27
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;omega
-- CAND 28
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;simp_all
-- CAND 29
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;intros;rfl
-- CAND 30
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;intros;omega
-- CAND 31
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;positivity
-- CAND 32
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;intros;simp_all
-- CAND 33
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;intros;positivity
-- CAND 34
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;norm_num[*] at*
-- CAND 35
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;intros;norm_num[*] at*
-- CAND 36
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;decide
-- CAND 37
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;aesop
-- CAND 38
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;rfl
-- CAND 39
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;omega
-- CAND 40
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;simp_all
-- CAND 41
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;intros;rfl
-- CAND 42
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;intros;omega
-- CAND 43
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;positivity
-- CAND 44
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;intros;simp_all
-- CAND 45
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;intros;positivity
-- CAND 46
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;norm_num[*] at*
-- CAND 47
example : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1 := by unfold OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1.H1;intros;norm_num[*] at*
-- FIN

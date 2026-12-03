import Mathlib
import FormalConjectures.ErdosProblems.«830»
import FormalConjectures.ErdosProblems.«835»
import FormalConjectures.ErdosProblems.«848»
import FormalConjectures.ErdosProblems.«852»
import FormalConjectures.ErdosProblems.«854»
set_option maxHeartbeats 40000

-- BEGIN Erdos830.erdos_830.variants.erdos.R1
section

/-! The density-zero argument in Erdős, *On amicable numbers* (1955), pp. 109–111.
The three inputs concern all positive integers and can be proved independently. -/

namespace OMA.R_Erdos830_erdos_830_variants_erdos_R1

open scoped ArithmeticFunction.sigma Classical
open Finset Filter Erdos830 Asymptotics

/-- Every fixed positive integer divides the divisor sum almost everywhere (Erdős, Lemma 2). -/
def H1 : Prop := ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop,
  (((Icc 1 N).filter (fun n => ¬ m ∣ σ 1 n)).card:ℝ) ≤ ε*N

/-- The contribution from divisors above B is small in density (Erdős, Lemma 3). -/
def H2 : Prop := ∀ η ε : ℝ, 0<η → 0<ε → ∃ B : ℕ, ∀ᶠ N : ℕ in atTop,
  (((Icc 1 N).filter (fun n => η ≤ ((σ 1 n : ℝ)/n) - (∑ d ∈ n.divisors.filter (· ≤ B), (1:ℝ)/d))).card:ℝ) ≤ ε*N

/-- Right continuity at 2 of the distribution of the abundancy ratio (Davenport). -/
def H3 : Prop := ∀ ε : ℝ, 0<ε → ∃ η : ℝ, 0<η ∧ ∀ᶠ N : ℕ in atTop,
  (((Icc 1 N).filter (fun n => 2 < ((σ 1 n : ℝ)/n) ∧ ((σ 1 n : ℝ)/n) ≤ 2+η)).card:ℝ) ≤ ε*N

lemma ratio_eq {n : ℕ} (hn : 0<n) : ((σ 1 n : ℝ)/n) = ∑ d ∈ n.divisors, (1:ℝ)/d := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ArithmeticFunction.sigma_one_apply,Nat.cast_sum,← Nat.sum_div_divisors n (fun d => (d:ℝ)),Finset.sum_div]
  apply sum_congr rfl; intro d hd
  have hd' : (d:ℝ)≠0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd']
  field_simp

lemma compare {a b B : ℕ} (hb : 0<b) (ham : IsAmicable a b) (hfac : B.factorial ∣ σ 1 a) :
    (∑ d ∈ a.divisors.filter (· ≤ B), (1:ℝ)/d) ≤ (σ 1 b : ℝ)/b := by
  rw [ratio_eq hb]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro d hd
  obtain ⟨hd,hB⟩ := mem_filter.mp hd
  have hda := Nat.dvd_of_mem_divisors hd
  have h := (Nat.dvd_factorial (Nat.pos_of_mem_divisors hd) hB).trans hfac
  rw [ham.left] at h
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_add_iff_right hda).mpr h,hb.ne'⟩
end OMA.R_Erdos830_erdos_830_variants_erdos_R1
end
-- STEP Erdos830.erdos_830.variants.erdos.R1.H1
example : OMA.R_Erdos830_erdos_830_variants_erdos_R1.H1 := by
  unfold OMA.R_Erdos830_erdos_830_variants_erdos_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos830.erdos_830.variants.erdos.R1.H1
-- STEP Erdos830.erdos_830.variants.erdos.R1.H2
example : OMA.R_Erdos830_erdos_830_variants_erdos_R1.H2 := by
  unfold OMA.R_Erdos830_erdos_830_variants_erdos_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos830.erdos_830.variants.erdos.R1.H2
-- STEP Erdos830.erdos_830.variants.erdos.R1.H3
example : OMA.R_Erdos830_erdos_830_variants_erdos_R1.H3 := by
  unfold OMA.R_Erdos830_erdos_830_variants_erdos_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos830.erdos_830.variants.erdos.R1.H3
-- END Erdos830.erdos_830.variants.erdos.R1

-- BEGIN Erdos830.erdos_830.variants.pomerance.R1
section

/-! Pomerance's first bound A(x) ≤ x exp (-(log x)^(1/3)) for the number of amicable pairs
from his later bound A(x) ≤ x exp (-(1/2 + o(1)) sqrt (log x log log log x)), which is the
catalogue's Erdos830.erdos_830.variants.pomerance_stronger. Since
(1/2 + o(1)) sqrt (log x log log log x) is eventually at least (log x)^(1/3), the later bound
is eventually the smaller one; that comparison is a statement about real functions only. -/

namespace OMA.R_Erdos830_erdos_830_variants_pomerance_R1
open Filter Asymptotics

/-- Pomerance's bound with exponent (1/2 + o(1)) sqrt (log x log log log x). -/
def H1 : Prop := ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧ ∀ᶠ x : ℝ in atTop,
  Erdos830.A x ≤
    x * Real.exp (-(1 / 2 + o x) * Real.sqrt (Real.log x * Real.log (Real.log (Real.log x))))

/-- For o(x) tending to 0, the bound with exponent (1/2 + o(x)) sqrt (log x log log log x)
is eventually below the bound with exponent (log x)^(1/3). -/
def H2 : Prop := ∀ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) → ∀ᶠ x : ℝ in atTop,
  x * Real.exp (-(1 / 2 + o x) * Real.sqrt (Real.log x * Real.log (Real.log (Real.log x)))) ≤
    x * Real.exp (-Real.nthRoot 3 (Real.log x))
end OMA.R_Erdos830_erdos_830_variants_pomerance_R1
end
-- STEP Erdos830.erdos_830.variants.pomerance.R1.H1
example : OMA.R_Erdos830_erdos_830_variants_pomerance_R1.H1 := by
  unfold OMA.R_Erdos830_erdos_830_variants_pomerance_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos830.erdos_830.variants.pomerance.R1.H1
-- STEP Erdos830.erdos_830.variants.pomerance.R1.H2
example : OMA.R_Erdos830_erdos_830_variants_pomerance_R1.H2 := by
  unfold OMA.R_Erdos830_erdos_830_variants_pomerance_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos830.erdos_830.variants.pomerance.R1.H2
-- END Erdos830.erdos_830.variants.pomerance.R1

-- BEGIN Erdos835.erdos_835.variants.johnson.R1
section

/-!
# Erdős Problem 835 via a distinguished point

A coloring of the sets through one point extends by complementation when
sets sharing only that point have distinct colors.
-/

-- Credit: @Alewawa

open Finset SimpleGraph

namespace OMA.R_Erdos835_erdos_835_variants_johnson_R1

/-- Find an optimal coloring of the Johnson graph on the vertices through one point.
Deleting the distinguished point identifies this induced graph with J(2k-1,k-1). -/
def H1 : Prop :=
  ∃ (k : ℕ) (x : Fin (2 * k)), 3 ≤ k ∧ Even k ∧
    (J(2 * k, k).induce {v | x ∈ v.val}).Colorable (k + 1)

/-- Two blocks through the distinguished point that otherwise miss each other have
different colors in every optimal coloring of this induced graph.
This is Mendelsohn’s intersecting-block lemma, https://doi.org/10.4153/CJM-1970-117-0. -/
def H2 : Prop :=
  ∀ (k : ℕ) (x : Fin (2 * k)), 3 ≤ k → Even k →
    ∀ (c : (J(2 * k, k).induce {v | x ∈ v.val}).Coloring (Fin (k + 1)))
      (v w : {v : {s : Finset (Fin (2 * k)) // s.card = k} // x ∈ v.val}),
      v.val.val ∩ w.val.val = {x} → c v ≠ c w

lemma clique_lower_bound (k : ℕ) (hk : 3 ≤ k) :
    ((k + 1 : ℕ) : ℕ∞) ≤ J(2 * k, k).chromaticNumber := by
  classical
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (2 * k)))) (n := k - 1) (by simp; omega)
  let f (i : (sᶜ : Finset (Fin (2 * k)))) :
      {v : Finset (Fin (2 * k)) // v.card = k} :=
    ⟨insert i.val s, by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp i.property), hs]
      omega⟩
  apply SimpleGraph.le_chromaticNumber_of_pairwise_adj (ι := ↑(sᶜ : Finset (Fin (2 * k))))
    (f := f)
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hs]
    omega
  · intro i j hij
    have hi := Finset.mem_compl.mp i.property
    have hj := Finset.mem_compl.mp j.property
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have h : insert i.val s ∩ insert j.val s = s := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert]
      by_cases hz : z ∈ s
      · simp [hz]
      · simp only [hz, or_false, iff_false, not_and]
        exact fun he hf => hne (he.symm.trans hf)
    change (insert i.val s ∩ insert j.val s).card + 1 = k
    rw [h, hs]
    omega
end OMA.R_Erdos835_erdos_835_variants_johnson_R1
end
-- STEP Erdos835.erdos_835.variants.johnson.R1.H2
example : OMA.R_Erdos835_erdos_835_variants_johnson_R1.H2 := by
  unfold OMA.R_Erdos835_erdos_835_variants_johnson_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos835.erdos_835.variants.johnson.R1.H2
-- END Erdos835.erdos_835.variants.johnson.R1

-- ANC R Erdos835.erdos_835.variants.johnson.R1.H1.R1
section

-- Credit: @Alewawa

open Finset SimpleGraph

namespace OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1

/-- Color only blocks containing x and avoiding y. Deleting x gives J(2k-2,k-1).
The coloring is specified on all finsets for convenience, but the condition only
uses its values on this slice. -/
def H1 : Prop :=
  ∃ (k : ℕ) (x y : Fin (2 * k)), 3 ≤ k ∧ Even k ∧ x ≠ y ∧
    ∃ c : Finset (Fin (2 * k)) → Fin (k + 1),
      ∀ s : Finset (Fin (2 * k)), s.card + 1 = k → x ∈ s → y ∉ s →
        ∀ a ∉ s, ∀ b ∉ s, a ≠ y → b ≠ y → a ≠ b → c (insert a s) ≠ c (insert b s)

/-- In a proper edge coloring of the complete graph on k+1 vertices with k+1
colors, for k even, different vertices miss different colors. The diagonal is unused. -/
def H2 : Prop :=
  ∀ (k : ℕ), Even k → ∀ (Q : Finset (Fin (2 * k))), Q.card = k + 1 →
    ∀ e : Fin (2 * k) → Fin (2 * k) → Fin (k + 1),
      (∀ a ∈ Q, ∀ b ∈ Q, e a b = e b a) →
      (∀ a ∈ Q, ∀ b ∈ Q, ∀ d ∈ Q, b ≠ a → d ≠ a → b ≠ d → e a b ≠ e a d) →
      ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ i j : Fin (k + 1),
        (∀ t ∈ Q, t ≠ a → i ≠ e a t) → (∀ t ∈ Q, t ≠ b → j ≠ e b t) → i ≠ j

lemma missing_color {k : ℕ} (c : Finset (Fin (2 * k)) → Fin (k + 1))
    (s : Finset (Fin (2 * k))) (y : Fin (2 * k)) (hs : s.card + 1 = k) (hy : y ∉ s) :
    ∃ i : Fin (k + 1), ∀ a ∉ s, a ≠ y → i ≠ c (insert a s) := by
  classical
  let q := (insert y s)ᶜ
  have hq : q.card = k := by
    change ((insert y s)ᶜ).card = k
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hy]
    omega
  let used := q.image (fun a => c (insert a s))
  have hle : used.card ≤ k := (Finset.card_image_le).trans_eq hq
  have hne : used ≠ univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨i, hi⟩ := Classical.not_forall.mp (Finset.eq_univ_iff_forall.not.mp hne)
  refine ⟨i, fun a ha hay h => hi ?_⟩
  exact Finset.mem_image.mpr ⟨a, by simpa [q, hay] using ha, h.symm⟩

lemma insert_repr {α : Type*} [DecidableEq α] {s v : Finset α}
    (h : s ⊆ v) (hc : s.card + 1 = v.card) : ∃ a ∉ s, v = insert a s := by
  have hd : (v \ s).card = 1 := by rw [Finset.card_sdiff_of_subset h]; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hd
  have ham : a ∈ v \ s := by simp [ha]
  obtain ⟨hav, has⟩ := Finset.mem_sdiff.mp ham
  refine ⟨a, has, (Finset.eq_of_subset_of_card_le (Finset.insert_subset hav h) ?_).symm⟩
  rw [Finset.card_insert_of_notMem has, hc]
end OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1
end

-- ANC R Erdos835.erdos_835.variants.johnson.R1.H1.R1.H1.R1
section

/-!
# Two-choice extension for the punctured Johnson graph
-/

open Finset
open Relation

namespace OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1_H1_R1

/-- A coloring after deleting a third point, with the two missing colors at each
boundary vertex and a reachability test on those choices. -/
def H1 : Prop :=
  ∃ (k : ℕ) (x y z : Fin (2 * k)), 3 ≤ k ∧ Even k ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ∃ (c : Finset (Fin (2 * k)) → Fin (k + 1))
      (p : Finset (Fin (2 * k)) → Bool → Fin (k + 1)),
      let B := fun s : Finset (Fin (2 * k)) => s.card + 1 = k ∧ x ∈ s ∧ y ∉ s ∧ z ∉ s
      let r := fun u v : Finset (Fin (2 * k)) × Bool =>
        B u.1 ∧ B v.1 ∧ (u.1 ∩ v.1).card + 2 = k ∧ p u.1 u.2 = p v.1 (!v.2)
      (∀ s, B s → ∀ a ∉ s, ∀ b ∉ s, a ≠ y → b ≠ y → a ≠ z → b ≠ z → a ≠ b →
        c (insert a s) ≠ c (insert b s)) ∧
      (∀ s, B s → Function.Injective (p s) ∧
        ∀ a ∉ s, a ≠ y → a ≠ z → ∀ i, p s i ≠ c (insert a s)) ∧
      (∀ s, ¬ (ReflTransGen r (s, false) (s, true) ∧ ReflTransGen r (s, true) (s, false)))

/-- The reachability criterion for satisfiability of binary implications with
their contrapositives. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] (r : α × Bool → α × Bool → Prop),
    (∀ u v, r u v → r (v.1, !v.2) (u.1, !u.2)) →
    (∀ s, ¬ (ReflTransGen r (s, false) (s, true) ∧ ReflTransGen r (s, true) (s, false))) →
    ∃ f : α → Bool, ∀ u v, r u v → f u.1 = u.2 → f v.1 = v.2
end OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1_H1_R1
end

-- BEGIN Erdos835.erdos_835.variants.johnson.R1.H1.R1.H1.R1.H1.R1
section

/-!
# Cyclic exact cover on the distinguished-point slice
-/

open Finset SimpleGraph

namespace OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1_H1_R1_H1_R1

/-- One Steiner system through the fixed point, with one block in each
orbit of the rotations of the first seventeen points. -/
def H1 : Prop :=
  let rot := fun (i : Fin 17) (a : Fin 32) =>
    if a.val < 17 then Fin.ofNat 32 ((a.val + i.val) % 17) else a
  ∃ D : Finset (Finset (Fin 32)),
    (∀ S : Finset (Fin 32), S.card = 15 → (31 : Fin 32) ∈ S →
      ∃! a : Fin 32, a ∉ S ∧ insert a S ∈ D) ∧
    (∀ A : Finset (Fin 32), A.card = 16 → (31 : Fin 32) ∈ A →
      ∃! i : Fin 17, A.image (rot i) ∈ D)

/-- Transport an exact cover along injective relabelings. A covering by
the inverse images of a single class supplies a proper coloring. -/
def H2 : Prop :=
  ∀ (x : Fin 32) (r : Fin 17 → Fin 32 → Fin 32) (D : Finset (Finset (Fin 32))),
    (∀ i, Function.Injective (r i)) →
    (∀ i, r i x = x) →
    (∀ S : Finset (Fin 32), S.card = 15 → x ∈ S →
      ∃! a : Fin 32, a ∉ S ∧ insert a S ∈ D) →
    (∀ A : Finset (Fin 32), A.card = 16 → x ∈ A →
      ∃ i : Fin 17, A.image (r i) ∈ D) →
    ((J(32, 16)).induce {v | x ∈ v.val}).Colorable 17

lemma rot_injective (i : Fin 17) :
    Function.Injective (fun a : Fin 32 =>
      if a.val < 17 then Fin.ofNat 32 ((a.val + i.val) % 17) else a) := by
  intro a b h
  have he := congrArg Fin.val h
  have ha := Nat.mod_lt (a.val + i.val) (by decide : 0 < 17)
  have hb := Nat.mod_lt (b.val + i.val) (by decide : 0 < 17)
  by_cases ha' : a.val < 17 <;> by_cases hb' : b.val < 17
  all_goals
    apply Fin.ext
    simp only [ha', hb', if_true, if_false, Fin.val_ofNat] at he
    omega

lemma translate_cover : H2 := by
  classical
  intro x r D hr hfix hd hcover
  let pick (v : {v : {s : Finset (Fin 32) // s.card = 16} // x ∈ v.val}) :=
    (hcover v.val.val v.val.property v.property).choose
  have hpick (v : {v : {s : Finset (Fin 32) // s.card = 16} // x ∈ v.val}) :
      v.val.val.image (r (pick v)) ∈ D :=
    (hcover v.val.val v.val.property v.property).choose_spec
  refine ⟨SimpleGraph.Coloring.mk pick ?_⟩
  intro v w hvw he
  let f := r (pick v)
  have hfi : Function.Injective f := hr _
  let s := v.val.val ∩ w.val.val
  have hs : s.card + 1 = 16 := hvw
  have hxs : x ∈ s := mem_inter.mpr ⟨v.property, w.property⟩
  have hs' : (s.image f).card = 15 := by
    rw [card_image_of_injective _ hfi]
    omega
  have hxs' : x ∈ s.image f := mem_image.mpr ⟨x, hxs, hfix _⟩
  obtain ⟨a, ha, hA⟩ := OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1.insert_repr
    (s := s) inter_subset_left (hs.trans v.val.property.symm)
  obtain ⟨b, hb, hB⟩ := OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1.insert_repr
    (s := s) inter_subset_right (hs.trans w.val.property.symm)
  have missing (u : Fin 32) (hu : u ∉ s) : f u ∉ s.image f := by
    intro hm
    obtain ⟨t, ht, heq⟩ := mem_image.mp hm
    exact hu (hfi heq ▸ ht)
  have haD : insert (f a) (s.image f) ∈ D := by
    have h := hpick v
    change v.val.val.image f ∈ D at h
    rwa [hA, image_insert] at h
  have hbD : insert (f b) (s.image f) ∈ D := by
    have h := hpick w
    rw [← he] at h
    change w.val.val.image f ∈ D at h
    rwa [hB, image_insert] at h
  have hab := (hd (s.image f) hs' hxs').unique ⟨missing a ha, haD⟩ ⟨missing b hb, hbD⟩
  apply ha
  have heq := hfi hab
  exact mem_inter.mpr ⟨by rw [hA]; exact mem_insert_self _ _,
    by rw [hB, heq]; exact mem_insert_self _ _⟩
end OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1_H1_R1_H1_R1
end
-- STEP Erdos835.erdos_835.variants.johnson.R1.H1.R1.H1.R1.H1.R1.H2
example : OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1_H1_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos835.erdos_835.variants.johnson.R1.H1.R1.H1.R1.H1.R1.H2
-- END Erdos835.erdos_835.variants.johnson.R1.H1.R1.H1.R1.H1.R1

-- BEGIN Erdos835.erdos_835.variants.johnson.R3
section

/-! A reduction to a gap in the coefficients of the polynomial of the
field labels above each star. For seventeen colors it suffices to kill
the coefficients in degrees nine through sixteen. -/

-- Credit: @ellisjr

open Finset SimpleGraph Polynomial

namespace OMA.R_Erdos835_erdos_835_variants_johnson_R3

/-- Find field labels such that every star polynomial has a remainder of degree
less than half the field order after its leading monomial is removed.
Its derivative must be nonzero. -/
def H1 : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ (k+1).Prime ∧ ∃ c : Finset (Fin (2*k)) → ZMod (k+1),
    ∀ S : Finset (Fin (2*k)), S.card + 1 = k →
      ∃ g : Polynomial (ZMod (k+1)), 2 * g.natDegree < k+1 ∧ g.derivative ≠ 0 ∧
        (∏ a ∈ Sᶜ, (X - C (c (insert a S)))) = X^(k+1) + g

/-- A split degree-p polynomial with such a gap and nonzero derivative has
distinct roots. This is a local assertion about one list over a prime field. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → 3 ≤ p → ∀ (n : ℕ) (D : Finset (Fin n)), D.card = p →
    ∀ (f : Fin n → ZMod p) (g : Polynomial (ZMod p)),
      2 * g.natDegree < p → g.derivative ≠ 0 →
      (∏ a ∈ D, (X - C (f a))) = X^p + g → Set.InjOn f D

lemma extend_by_one {α : Type*} [DecidableEq α] {S U : Finset α}
    (sub : S ⊆ U) (size : S.card + 1 = U.card) :
    ∃ a ∉ S, insert a S = U := by
  have h : (U \ S).card = 1 := by rw [Finset.card_sdiff_of_subset sub]; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have hin : a ∈ U \ S := by rw [ha]; exact Finset.mem_singleton_self _
  refine ⟨a, (Finset.mem_sdiff.mp hin).2, ?_⟩
  rw [Finset.insert_eq, ← ha, Finset.sdiff_union_of_subset sub]

lemma star_lower_bound (k : ℕ) (hk : 3 ≤ k) :
    ((k+1 : ℕ) : ℕ∞) ≤ J(2*k, k).chromaticNumber := by
  classical
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin (2*k))))
    (n := k-1) (by simp; omega)
  let b (a : ↑(Sᶜ : Finset (Fin (2*k)))) : {U : Finset (Fin (2*k)) // U.card = k} :=
    ⟨insert a.1 S, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.2), hS]; omega⟩
  apply SimpleGraph.le_chromaticNumber_of_pairwise_adj (f := b)
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hS]
    omega
  · intro a z hne
    have haz : a.1 ≠ z.1 := fun h => hne (Subtype.ext h)
    change (insert a.1 S ∩ insert z.1 S).card + 1 = k
    rw [Finset.insert_inter_of_notMem (by simp [haz, Finset.mem_compl.mp a.2]),
      Finset.inter_eq_left.mpr (Finset.subset_insert _ _), hS]
    omega
end OMA.R_Erdos835_erdos_835_variants_johnson_R3
end
-- STEP Erdos835.erdos_835.variants.johnson.R3.H2
example : OMA.R_Erdos835_erdos_835_variants_johnson_R3.H2 := by
  unfold OMA.R_Erdos835_erdos_835_variants_johnson_R3.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos835.erdos_835.variants.johnson.R3.H2
-- END Erdos835.erdos_835.variants.johnson.R3

-- BEGIN Erdos835.johnson_chromaticNumber.R1
section

-- Reduction Erdos835.johnson_chromaticNumber.R1 of Erdős Problem 835 — johnson chromaticNumber
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 835: the composite case and the `p - 1` case

The question is whether the chromatic number of the Johnson graph `J(2k, k)` always beats
`k + 1`, i.e. `k + 2 ≤ χ(J(2k, k))` for every `k ≥ 3`.

For `k ≥ 3` the number `k + 1` is at least `4`, so it is either composite or prime, and the two
cases are two different pieces of mathematics:

* `H1` is the case where `k + 1` is composite.  This is Ma and Tang's theorem [MT25]: the
  chromatic number is greater than `k + 1`.  It covers every *odd* `k`, because then `k + 1` is
  even and at least `4` — this is exactly the implication proved in the module as
  `johnsonGraph_chromaticNumber_odd_of_johnson_chromaticNumber_composite`.
* `H2` is the case where `k + 1` is prime, i.e. `k = p - 1` with `p` prime.  This is the half
  nobody knows: it is verified only for `k ≤ 202` (that is `p ≤ 203`), and the problem asks
  about every prime `p`.

The reduction's content is the case split on `Nat.Prime (k + 1)`.

*References:*
- [erdosproblems.com/835](https://www.erdosproblems.com/835)
- [MT25] Ma and Tang, *On Problem 835*,
  https://github.com/QuanyuTang/erdos-problem-835/blob/main/On_Problem_835.pdf
-/

namespace OMA.R_Erdos835_johnson_chromaticNumber_R1

open Finset SimpleGraph
open scoped Nat SimpleGraph

/-- The composite case: if `k + 1` is composite then `χ(J(2k, k)) > k + 1` (Ma and Tang). -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k + 1).Composite → k + 2 ≤ χ(J(2 * k, k))

/-- The remaining case: if `k + 1` is prime, so `k = p - 1`, then `χ(J(2k, k)) > k + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k + 1).Prime → k + 2 ≤ χ(J(2 * k, k))
end OMA.R_Erdos835_johnson_chromaticNumber_R1
end
-- STEP Erdos835.johnson_chromaticNumber.R1.H1
example : OMA.R_Erdos835_johnson_chromaticNumber_R1.H1 := by
  unfold OMA.R_Erdos835_johnson_chromaticNumber_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos835.johnson_chromaticNumber.R1.H1
-- END Erdos835.johnson_chromaticNumber.R1

-- BEGIN Erdos848.erdos_848.R1
section

/-! Port of the finite colouring argument of A. C. Li,
crabsatellite/erdos-848-squarefree-product at 4c367cc6bc5a22641ac15935dd92d1df2236e9d7,
under Apache-2.0. The publication uses the positive closed interval and cuts
the explicit colouring certificate at five million. The pinned range starts
at zero. Beyond the cut, only sets meeting the complements of both candidate
residue classes require the large-range estimate. -/
-- Credit: @marcusbuffett

open Finset Erdos848
namespace OMA.R_Erdos848_erdos_848_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 5000000 → ∃ c : ℕ → ℕ,
  (∀ x ∈ Icc 1 n, ¬ Squarefree (x*x+1) → c x ∈ (Icc 1 n).filter (fun i => i % 25 = 7)) ∧
  ∀ x ∈ Icc 1 n, ¬ Squarefree (x*x+1) → ∀ y ∈ Icc 1 n, ¬ Squarefree (y*y+1) →
    x ≠ y → c x = c y → Squarefree (x*y+1)

def H2 : Prop := ∀ n : ℕ, 5000000 < n → ∀ A : Finset ℕ, A ⊆ Icc 1 n →
  NonSquarefreeProductProp A → (∃ x ∈ A, x % 25 ≠ 7) → (∃ y ∈ A, y % 25 ≠ 18) →
  A.card ≤ ((Icc 1 n).filter (fun i => i % 25 = 7)).card
end OMA.R_Erdos848_erdos_848_R1
end
-- STEP Erdos848.erdos_848.R1.H1
example : OMA.R_Erdos848_erdos_848_R1.H1 := by
  unfold OMA.R_Erdos848_erdos_848_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos848.erdos_848.R1.H1
-- END Erdos848.erdos_848.R1

-- BEGIN Erdos848.erdos_848.R2
section

/-!
# Finite endpoint reduction for Erdős 848

Between successive arrivals of the residue 7 modulo 25 the extremal
candidate has constant size. A counterexample therefore restricts to
exactly one more than that size and can be moved to the right endpoint.
Neither individual residue class 7 or 18 can contain the resulting set.
The intermediate hypothesis retains only these mixed witnesses.

The count of a residue class uses the Apache-2.0 formalization of Sawhney's
argument by Raymond Jung and contributors, commit
1cc2ac8e9d70516e979733c6ea5c4d2eb652d1f5 of
https://github.com/The-Obstacle-Is-The-Way/erdos-banger .
The small intervals have short finite colouring certificates. The explicit
tail bound quantifies the argument of Sawhney, using the Lean proof above.
A separate complete computational proof is available in A. C. Li's repository
https://github.com/crabsatellite/erdos-848-squarefree-product .
Endpoint reduction and finite-range formulation by @Deldor14.
-/

namespace OMA.R_Erdos848_erdos_848_R2
open Erdos848

lemma card_range_filter_mod25_eq (r : ℕ) (hr : r ≤ 24) (N : ℕ) :
    ((Finset.range N).filter (fun n => n % 25 = r)).card = (N + (24 - r)) / 25 := by
  classical
  have hr_lt : r < 25 := lt_of_le_of_lt hr (by decide : 24 < 25)
  set K : ℕ := (N + (24 - r)) / 25
  have hbij :
      ((Finset.range N).filter (fun n => n % 25 = r)).card = (Finset.range K).card := by
    refine (Finset.card_bij (s := Finset.range K) (t := (Finset.range N).filter (fun n => n % 25 = r))
      (i := fun k _hk => 25 * k + r) ?_ ?_ ?_).symm
    · intro k hk
      have hk' : k < K := by simpa [Finset.mem_range] using hk
      have hk1 : k + 1 ≤ K := Nat.succ_le_iff.2 hk'
      have hmul : 25 * (k + 1) ≤ 25 * K := Nat.mul_le_mul_left 25 hk1
      have hK : 25 * K ≤ N + (24 - r) := by
        simpa [K] using Nat.mul_div_le (N + (24 - r)) 25
      have hmul' : 25 * (k + 1) ≤ N + (24 - r) := le_trans hmul hK
      have hlt : 25 * k + r < N := by omega
      simp [Finset.mem_filter, Finset.mem_range, hlt, Nat.add_mod, hr_lt]
    · intro k₁ _hk₁ k₂ _hk₂ h
      have h' : 25 * k₁ = 25 * k₂ := Nat.add_right_cancel h
      exact Nat.mul_left_cancel (by decide : 0 < 25) h'
    · intro a ha
      have ha' : a < N ∧ a % 25 = r := by
        simpa [Finset.mem_filter, Finset.mem_range] using ha
      have ha_eq : 25 * (a / 25) + r = a := by
        have h := Nat.mod_add_div a 25
        simpa [ha'.2, Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
      refine ⟨a / 25, ?_, ?_⟩
      · have hlt : 25 * (a / 25) + r < N := by simpa [ha_eq] using ha'.1
        have hmul : 25 * ((a / 25) + 1) ≤ N + (24 - r) := by omega
        have hle : a / 25 + 1 ≤ K := by
          have hmul' : (a / 25 + 1) * 25 ≤ N + (24 - r) := by
            simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul
          have := (Nat.le_div_iff_mul_le (k0 := (by decide : 0 < 25))).2 hmul'
          simpa [K] using this
        have hltK : a / 25 < K := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle
        simpa [Finset.mem_range] using hltK
      · exact ha_eq
  simpa [Finset.card_range, K] using hbij


/-- Finite initial intervals covered by explicit colour certificates. -/
def H1 : Prop := ∀ N : ℕ, N ≤ 20007 → Erdos848For N

/-- Only mixed sets of exactly k+1 points at the remaining endpoints need a squarefree pair. -/
def H2 : Prop := ∀ k : ℕ, 20007 < 25*k+7 → 25*k+7 < 2^4651 →
  ∀ B : Finset ℕ, B ⊆ Finset.range (25*k+7) → B.card = k+1 →
    (∃ a ∈ B, a % 25 ≠ 7) → (∃ b ∈ B, b % 25 ≠ 18) →
    ∃ a ∈ B, ∃ b ∈ B, Squarefree (a*b+1)

/-- An explicit sufficient threshold in the large-interval theorem. -/
def H3 : Prop := ∀ N : ℕ, 2^4651 ≤ N → Erdos848For N
end OMA.R_Erdos848_erdos_848_R2
end
-- STEP Erdos848.erdos_848.R2.H1
example : OMA.R_Erdos848_erdos_848_R2.H1 := by
  unfold OMA.R_Erdos848_erdos_848_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos848.erdos_848.R2.H1
-- STEP Erdos848.erdos_848.R2.H3
example : OMA.R_Erdos848_erdos_848_R2.H3 := by
  unfold OMA.R_Erdos848_erdos_848_R2.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos848.erdos_848.R2.H3
-- END Erdos848.erdos_848.R2

-- BEGIN Erdos848.erdos_848.R2.H2.R1
section
/-!
A finite Hall reduction for Erdős 848. The underlying Hall-cut formulation
is due to Alex Chengyu Li (https://github.com/crabsatellite/erdos-848-squarefree-product).
We restrict mixed obstructions to sets minimal under deletion. Kernel-verified
certificates are available for the prefix and the explicit tail.
-/
namespace Erdos848Hall
open Finset Erdos848
variable (gamma : Finset ℕ → Finset ℕ → Finset ℕ)
variable (gamma_eq : ∀ base X, gamma base X = base.filter (fun a => ∃ b∈X, Squarefree (a*b+1)))
include gamma_eq

theorem gamma_mono {base X Y : Finset ℕ} (sub : X⊆Y) : gamma base X ⊆ gamma base Y := by
  rw [gamma_eq,gamma_eq]
  intro a h
  obtain ⟨aB,b,bX,e⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨aB,b,sub bX,e⟩

theorem minimal_obstruction {base Y : Finset ℕ} (bad : (gamma base Y).card < Y.card) :
    ∃ X⊆Y, (X.Nonempty ∧ (gamma base X).card+1=X.card ∧ (∀ a∈gamma base X, ∃ b∈X, ∃ c∈X, b≠c ∧ Squarefree (a*b+1) ∧ Squarefree (a*c+1))) := by
  classical
  let failures := Y.powerset.filter (fun X => (gamma base X).card<X.card)
  have member : Y∈failures := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩
  obtain ⟨X,hX,m⟩ := failures.exists_min_image Finset.card ⟨Y,member⟩
  obtain ⟨sX,bX⟩ := mem_filter.mp hX
  have sub := mem_powerset.mp sX
  have non : X.Nonempty := card_pos.mp (Nat.zero_lt_of_lt bX)
  have good (b : ℕ) (hb : b∈X) : (X.erase b).card≤(gamma base (X.erase b)).card := by
    by_contra! defect
    have e : X.erase b∈failures := mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans sub),defect⟩
    have m' := m _ e
    exact (card_erase_lt_of_mem hb).not_ge m'
  have eq (b : ℕ) (hb : b∈X) : gamma base (X.erase b)=gamma base X := by
    apply Finset.eq_of_subset_of_card_le (gamma_mono gamma gamma_eq (erase_subset ..))
    have size := good b hb
    have card := card_erase_add_one hb
    omega
  refine ⟨X,sub,non,?_,?_⟩
  · obtain ⟨b,hb⟩ := non
    have size := good b hb
    rw [eq b hb] at size
    have card := card_erase_add_one hb
    omega
  · intro a ha
    obtain ⟨_,b,hb,ab⟩ := mem_filter.mp ((gamma_eq _ _) ▸ ha)
    have h' : a∈gamma base (X.erase b) := (eq b hb).symm ▸ ha
    obtain ⟨_,c,hc,ac⟩ := mem_filter.mp ((gamma_eq _ _) ▸ h')
    exact ⟨b,hb,c,(mem_erase.mp hc).2,(mem_erase.mp hc).1.symm,ab,ac⟩

theorem critical_of_counterexample {N : ℕ} {A : Finset ℕ}
    (sub : A ⊆ range N) (adm : NonSquarefreeProductProp A) (bad : (A₇ N).card < A.card) :
    ∃ X ⊆ range N \ A₇ N, NonSquarefreeProductProp X ∧ (X.Nonempty ∧ (gamma (A₇ N) X).card+1=X.card ∧ (∀ a∈gamma (A₇ N) X, ∃ b∈X, ∃ c∈X, b≠c ∧ Squarefree (a*b+1) ∧ Squarefree (a*c+1))) := by
  classical
  let base := A₇ N
  let Y := A \ base
  have Ysub : Y⊆A := sdiff_subset
  have gammaSep : Disjoint (gamma base Y) (A∩base) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨_,b,hy,ab⟩ := mem_filter.mp ((gamma_eq _ _) ▸ ha)
    exact adm a (mem_inter.mp hb).1 b (Ysub hy) ab
  have union_sub : gamma base Y ∪ (A∩base) ⊆ base :=
    union_subset (by rw [gamma_eq]; exact filter_subset ..) inter_subset_right
  have counts := card_le_card union_sub
  rw [card_union_of_disjoint gammaSep] at counts
  have split := card_sdiff_add_card_inter A base
  have fail : (gamma base Y).card<Y.card := by
    change base.card<A.card at bad
    dsimp only [Y] at counts ⊢
    omega
  obtain ⟨X,hX,w⟩ := minimal_obstruction gamma gamma_eq fail
  refine ⟨X,?_,?_,w⟩
  · intro a ha
    have ay := mem_sdiff.mp (hX ha)
    exact mem_sdiff.mpr ⟨sub ay.1,ay.2⟩
  · exact fun a ha b hb => adm a (Ysub (hX ha)) b (Ysub (hX hb))


end Erdos848Hall

namespace OMA.R_Erdos848_erdos_848_R2_H2_R1
open Finset Erdos848 Erdos848Hall


/-- Finite prefix, for which an explicit coloring certificate is available. -/
def H1 : Prop := ∀ N : ℕ, N ≤ 210007 → Erdos848For N

/-- Hall's condition from the opposite residue class at the remaining endpoints. -/
def H2 : Prop := ∀ k : ℕ, 210007<25*k+7 → 25*k+7<10^13 →
  ∀ X⊆(range (25*k+7)).filter (fun x => x%25=18), X.card ≤
    ((A₇ (25*k+7)).filter (fun a => ∃ b∈X,Squarefree (a*b+1))).card

/-- Every mixed, compatible outside set with a Hall defect contains a minimal
obstruction with deficit one and at least two edges to every one of its neighbors. -/
def H3 : Prop := ∀ k : ℕ, 210007<25*k+7 → 25*k+7<10^13 →
  ∀ X⊆range (25*k+7) \ A₇ (25*k+7), NonSquarefreeProductProp X →
    (∃ x∈X, x%25≠18) →
      let Γ := (A₇ (25*k+7)).filter (fun a => ∃ b∈X, Squarefree (a*b+1))
      ¬ (X.Nonempty ∧ Γ.card+1=X.card ∧
        ∀ a∈Γ, ∃ b∈X, ∃ c∈X, b≠c ∧ Squarefree (a*b+1) ∧ Squarefree (a*c+1))

/-- Explicit analytic tail proved using the two-stage prime-counting estimate,
the Pell gap and the complementary-divisor bound for quadratic congruences. -/
def H4 : Prop := ∀ N : ℕ, 10^13 ≤ N → Erdos848For N
end OMA.R_Erdos848_erdos_848_R2_H2_R1
end
-- STEP Erdos848.erdos_848.R2.H2.R1.H1
example : OMA.R_Erdos848_erdos_848_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos848_erdos_848_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos848.erdos_848.R2.H2.R1.H1
-- STEP Erdos848.erdos_848.R2.H2.R1.H4
example : OMA.R_Erdos848_erdos_848_R2_H2_R1.H4 := by
  unfold OMA.R_Erdos848_erdos_848_R2_H2_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos848.erdos_848.R2.H2.R1.H4
-- END Erdos848.erdos_848.R2.H2.R1

-- BEGIN Erdos848.erdos_848.R3
section
/-! The three regimes and endpoint convention follow MacchaCat/erdos848,
commit 99b8d9bf40fdd090a2a117328c5707ca21ec748e (Apache-2.0).
The finite colouring, finite analytic interval estimates, and asymptotic analytic
estimate respectively establish the three independent size bounds below. -/
namespace OMA.R_Erdos848_erdos_848_R3
open Erdos848

def H1 : Prop := ∀ N : ℕ, N ≤ 986746 → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
  (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a*b+1)) → A.card ≤ (N+18)/25

def H2 : Prop := ∀ N : ℕ, 986747 ≤ N → N ≤ 160000000 → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
  (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a*b+1)) → A.card ≤ (N+18)/25

def H3 : Prop := ∀ N : ℕ, 160000000 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
  (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a*b+1)) → A.card ≤ (N+18)/25

lemma countSeven (N : ℕ) : (A₇ N).card = (N+17)/25 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    unfold A₇ at ih ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega
end OMA.R_Erdos848_erdos_848_R3
end
-- STEP Erdos848.erdos_848.R3.H1
example : OMA.R_Erdos848_erdos_848_R3.H1 := by
  unfold OMA.R_Erdos848_erdos_848_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos848.erdos_848.R3.H1
-- END Erdos848.erdos_848.R3

-- BEGIN Erdos852.erdos_852.parts.ii.R1
section

-- Reduction Erdos852.erdos_852.parts.ii.R1 of Erdős Problem 852 — ii
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos852_erdos_852_parts_ii_R1

open Erdos852

open Filter

def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n : ℝ) < x → ∀ H : ℕ, DistinctGapRun n H → (H : ℝ) ≤ C * Real.log x / Real.log (Real.log x)

def H2 : Prop := ∀ C ε : ℝ, 0 < C → 0 < ε → ∀ᶠ x : ℝ in atTop, C * Real.log x / Real.log (Real.log x) ≤ ε * Real.log x
end OMA.R_Erdos852_erdos_852_parts_ii_R1
end
-- STEP Erdos852.erdos_852.parts.ii.R1.H2
example : OMA.R_Erdos852_erdos_852_parts_ii_R1.H2 := by
  unfold OMA.R_Erdos852_erdos_852_parts_ii_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos852.erdos_852.parts.ii.R1.H2
-- END Erdos852.erdos_852.parts.ii.R1

-- BEGIN Erdos854.erdos_854.parts.ii.R1
section

-- Reduction Erdos854.erdos_854.parts.ii.R1 of Erdős Problem 854 (Part ii)
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Pointwise Gap-Bound Reduction of Erdős Problem 854 (Part ii)

Reduces Erdős Problem 854(ii) (`∃ c > 0, ∀ᶠ k, c * maxGap (kthPrimorial k) ≤ (gapSet (kthPrimorial k)).card`)
into two exact, lossless components:
1. `H1`: **Supremum & Rational-Constant Bridge** — eliminates `maxGap` (`Finset.sup`), real
   constants `c > 0`, and real casts by proving that a uniform integer multiplier `D ≥ 1` bounding
   every individual gap `g ∈ gapSet (kthPrimorial k)` by `D * (gapSet (kthPrimorial k)).card`
   implies `Erdos854.erdos_854.parts.ii`.
2. `H2`: **Pure-`ℕ` Pointwise Gap-Count Core** — existence of `D ≥ 1` such that eventually every
   gap `g ∈ gapSet (kthPrimorial k)` satisfies `g ≤ D * (gapSet (kthPrimorial k)).card`.
-/

namespace OMA.R_Erdos854_erdos_854_parts_ii_R1

open Filter
open scoped Classical

/-- Supremum and rational-constant bridge: an integer constant `D ≥ 1` such that eventually every
gap `g ∈ gapSet (kthPrimorial k)` satisfies `g ≤ D * (gapSet (kthPrimorial k)).card` implies
`Erdos854.erdos_854.parts.ii`. -/
def H1 : Prop :=
  (∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ k : ℕ in atTop,
    ∀ g ∈ Erdos854.gapSet (Erdos854.kthPrimorial k),
      g ≤ D * (Erdos854.gapSet (Erdos854.kthPrimorial k)).card) →
  ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    c * (Erdos854.maxGap (Erdos854.kthPrimorial k) : ℝ) ≤
      ((Erdos854.gapSet (Erdos854.kthPrimorial k)).card : ℝ)

/-- Pure-`ℕ` pointwise gap-count core: there exists `D ≥ 1` such that for all sufficiently large
`k`, every coprime-residue gap `g` of the `k`-th primorial satisfies
`g ≤ D * (gapSet (kthPrimorial k)).card`. -/
def H2 : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ k : ℕ in atTop,
    ∀ g ∈ Erdos854.gapSet (Erdos854.kthPrimorial k),
      g ≤ D * (Erdos854.gapSet (Erdos854.kthPrimorial k)).card
end OMA.R_Erdos854_erdos_854_parts_ii_R1
end
-- STEP Erdos854.erdos_854.parts.ii.R1.H1
example : OMA.R_Erdos854_erdos_854_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos854_erdos_854_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos854.erdos_854.parts.ii.R1.H1
-- END Erdos854.erdos_854.parts.ii.R1

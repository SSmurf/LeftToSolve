import Mathlib
import FormalConjectures.ErdosProblems.«774»
import FormalConjectures.ErdosProblems.«782»
import FormalConjectures.ErdosProblems.«786»
import FormalConjectures.ErdosProblems.«78»
import Mathlib.Data.Finset.Union
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic
set_option maxHeartbeats 40000

-- BEGIN Erdos774.erdos_774.R1
section

-- Credit: @LDJAI
namespace OMA.R_Erdos774_erdos_774_R1

open scoped BigOperators

/-- Weighted extraction, known by Bourgain (1985), once the unweighted proportional
    extraction bound has been converted to a uniform Sidon bound. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∀ F : Finset ℕ,
      (∀ B : Finset ℕ, B ⊆ F →
        ∃ S ⊆ B, (S.card : ℝ) ≥ c * B.card ∧ Set.IsDissociated (↑S : Set ℕ)) →
      ∀ w : ℕ → ℝ, (∀ n ∈ F, 0 ≤ w n) →
        ∃ S ⊆ F, Set.IsDissociated (↑S : Set ℕ) ∧
          (∑ n ∈ S, w n) ≥ δ * (∑ n ∈ F, w n)

/-- The remaining finite weighted decomposition problem; this is a conjectural step. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 0 < k ∧ ∀ F : Finset ℕ,
      (∀ w : ℕ → ℝ, (∀ n ∈ F, 0 ≤ w n) →
        ∃ S ⊆ F, Set.IsDissociated (↑S : Set ℕ) ∧
          (∑ n ∈ S, w n) ≥ δ * (∑ n ∈ F, w n)) →
      ∃ D : Fin k → Set ℕ, (∀ i, Set.IsDissociated (D i)) ∧
        (↑F : Set ℕ) ⊆ ⋃ i, D i

theorem good_mono {k : ℕ} {A B : Set ℕ} {f : ℕ → Fin k} (h : (∀ i, Set.IsDissociated {n | n ∈ B ∧ f n = i}))
    (hAB : A ⊆ B) : (∀ i, Set.IsDissociated {n | n ∈ A ∧ f n = i}) := by
  intro i S hS T hT heq
  apply h i (fun x hx => ⟨hAB (hS hx).1, (hS hx).2⟩)
    (fun x hx => ⟨hAB (hT hx).1, (hT hx).2⟩) heq

/-- A finite coloring condition only depends on finitely many coordinates. -/
theorem good_congr {k : ℕ} {F : Finset ℕ} {f g : ℕ → Fin k}
    (h : ∀ n ∈ F, f n = g n) : (∀ i, Set.IsDissociated {n | n ∈ (↑F : Set ℕ) ∧ f n = i}) ↔ (∀ i, Set.IsDissociated {n | n ∈ (↑F : Set ℕ) ∧ g n = i}) := by
  have e (i : Fin k) : {n | n ∈ (↑F : Set ℕ) ∧ f n = i} =
      {n | n ∈ (↑F : Set ℕ) ∧ g n = i} := by
    ext n
    constructor
    · rintro ⟨hn, hc⟩
      exact ⟨hn, (h n hn).symm.trans hc⟩
    · rintro ⟨hn, hc⟩
      exact ⟨hn, (h n hn).trans hc⟩
  simp only [e]

/-- Uniformly colorable finite subsets imply uniform colorability of the whole set. -/
theorem finite_iff_global (A : Set ℕ) (k : ℕ)
    (h : ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ A →
      ∃ f : ℕ → Fin k, (∀ i, Set.IsDissociated {n | n ∈ (↑F : Set ℕ) ∧ f n = i})) :
    ∃ f : ℕ → Fin k, (∀ i, Set.IsDissociated {n | n ∈ A ∧ f n = i}) := by
  classical
  let : TopologicalSpace (Fin k) := ⊥
  let : DiscreteTopology (Fin k) := ⟨rfl⟩
  let I := {F : Finset ℕ // (↑F : Set ℕ) ⊆ A}
  let : Nonempty I := ⟨⟨∅, by simp⟩⟩
  let C : I → Set (ℕ → Fin k) := fun F => {f | (∀ i, Set.IsDissociated {n | n ∈ (↑F.val : Set ℕ) ∧ f n = i})}
  have hcl (F : I) : IsClosed (C F) := by
    let R : (ℕ → Fin k) → (F.val → Fin k) := fun f n => f n.val
    let D : Set (F.val → Fin k) := {g | ∃ f : ℕ → Fin k, (∀ i, Set.IsDissociated {n | n ∈ (↑F.val : Set ℕ) ∧ f n = i}) ∧ R f = g}
    have he : C F = R ⁻¹' D := by
      ext f
      change (∀ i, Set.IsDissociated {n | n ∈ (↑F.val : Set ℕ) ∧ f n = i}) ↔ ∃ g : ℕ → Fin k, (∀ i, Set.IsDissociated {n | n ∈ (↑F.val : Set ℕ) ∧ g n = i}) ∧ R g = R f
      constructor
      · exact fun hf => ⟨f, hf, rfl⟩
      · rintro ⟨g, hg, he⟩
        exact (good_congr (fun n hn => congrFun he ⟨n, hn⟩)).mp hg
    have hc : Continuous R := continuous_pi (fun n => continuous_apply n.val)
    rw [he]
    exact D.toFinite.isClosed.preimage hc
  have hd : Directed (· ⊇ ·) C := by
    intro F G
    let H : I := ⟨F.val ∪ G.val, by
      simpa only [Finset.coe_union] using Set.union_subset F.prop G.prop⟩
    refine ⟨H, ?_, ?_⟩
    · intro f hf
      exact good_mono hf (by intro x hx; exact Finset.mem_union_left _ hx)
    · intro f hf
      exact good_mono hf (by intro x hx; exact Finset.mem_union_right _ hx)
  have hnon (F : I) : (C F).Nonempty := h F.val F.prop
  have hcompact (F : I) : IsCompact (C F) := (hcl F).isCompact
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hd hnon hcompact hcl
  refine ⟨f, ?_⟩
  intro i S hS T hT he
  let F : I := ⟨S ∪ T, by
    intro n hn
    rcases Finset.mem_union.mp hn with hS' | hT'
    · exact (hS hS').1
    · exact (hT hT').1⟩
  have hf' : (∀ i, Set.IsDissociated {n | n ∈ (↑F.val : Set ℕ) ∧ f n = i}) := Set.mem_iInter.mp hf F
  apply hf' i _ _ he
  · intro n hn
    exact ⟨Finset.mem_union_left _ hn, (hS hn).2⟩
  · intro n hn
    exact ⟨Finset.mem_union_right _ hn, (hT hn).2⟩

/-- Colorability gives a finite union of dissociated sets. -/
theorem cover_of_good {A : Set ℕ} {k : ℕ} {f : ℕ → Fin k} (h : (∀ i, Set.IsDissociated {n | n ∈ A ∧ f n = i})) :
    ∃ D : Fin k → Set ℕ, (∀ i, Set.IsDissociated (D i)) ∧ A = ⋃ i, D i := by
  refine ⟨fun i => {n | n ∈ A ∧ f n = i}, h, ?_⟩
  ext n
  simp

/-- A finite dissociated cover can be refined to a coloring. -/
theorem good_of_cover {A : Set ℕ} {k : ℕ} (hk : 0 < k)
    {D : Fin k → Set ℕ} (hD : ∀ i, Set.IsDissociated (D i))
    (hA : A ⊆ ⋃ i, D i) :
    ∃ f : ℕ → Fin k, (∀ i, Set.IsDissociated {n | n ∈ A ∧ f n = i}) := by
  classical
  have h (n : ℕ) (hn : n ∈ A) : ∃ i, n ∈ D i := Set.mem_iUnion.mp (hA hn)
  let f (n : ℕ) : Fin k := if hn : n ∈ A then (h n hn).choose else ⟨0,hk⟩
  refine ⟨f, ?_⟩
  intro i S hS T hT heq
  have hsub : {n | n ∈ A ∧ f n = i} ⊆ D i := by
    intro n hn
    change n ∈ A ∧ f n = i at hn
    have hf : f n = (h n hn.1).choose := dif_pos hn.1
    rw [← hn.2, hf]
    exact (h n hn.1).choose_spec
  exact hD i (fun n hn => hsub (hS hn)) (fun n hn => hsub (hT hn)) heq


end OMA.R_Erdos774_erdos_774_R1
end
-- STEP Erdos774.erdos_774.R1.H1
example : OMA.R_Erdos774_erdos_774_R1.H1 := by
  unfold OMA.R_Erdos774_erdos_774_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos774.erdos_774.R1.H1
-- END Erdos774.erdos_774.R1

-- BEGIN Erdos774.erdos_774.R1.H2.R1
section

/-!
# Bounded-length relations in the finite Sidon decomposition problem

Bourgain's Proposition 3.2 in *Propriétés de décomposition pour les ensembles
de Sidon* (1983) partitions a Sidon set into pieces without relations of any
given bounded length. The first hypothesis is its finite quantitative form
under proportional dissociation. The second asks for a uniform full cover
only on sets where all sufficiently short relations have already been removed.
The length threshold may depend on the extraction proportion.
-/
-- Credit: @VestigeClub

open Finset

namespace OMA.R_Erdos774_erdos_774_R1_H2_R1

/-- Extension by zero passes the weighted extraction property to every
subset, with exactly the same proportion. -/
private theorem restrict_weights {δ : ℝ} {F B : Finset ℕ} (sub : B ⊆ F)
    (extract : ∀ w : ℕ → ℝ, (∀ n ∈ F, 0 ≤ w n) →
      ∃ S ⊆ F, Set.IsDissociated (↑S : Set ℕ) ∧
        (∑ n ∈ S, w n) ≥ δ * (∑ n ∈ F, w n)) :
    ∀ w : ℕ → ℝ, (∀ n ∈ B, 0 ≤ w n) →
      ∃ S ⊆ B, Set.IsDissociated (↑S : Set ℕ) ∧
        (∑ n ∈ S, w n) ≥ δ * (∑ n ∈ B, w n) := by
  classical
  intro w positive
  let v (n : ℕ) := if n ∈ B then w n else 0
  have nonneg (n : ℕ) (_ : n ∈ F) : 0 ≤ v n := by
    by_cases hn : n ∈ B
    · simpa [v, hn] using positive n hn
    · simp [v, hn]
  obtain ⟨S, _, indep, heavy⟩ := extract v nonneg
  have restrict_sum (T : Finset ℕ) : (∑ n ∈ T, v n) =
      ∑ n ∈ T.filter (· ∈ B), w n := by
    rw [Finset.sum_filter]
  have whole : F.filter (· ∈ B) = B := by
    ext n
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨sub h, h⟩⟩
  refine ⟨S.filter (· ∈ B), fun _ h => (mem_filter.mp h).2, ?_, ?_⟩
  · intro X hX Y hY equal
    exact indep (fun n hn => (mem_filter.mp (hX hn)).1)
      (fun n hn => (mem_filter.mp (hY hn)).1) equal
  · simpa only [restrict_sum, whole] using heavy

/-- Finite quantitative bounded-length decomposition. The input uses just
cardinalities. A relation of support at most r would lie in one of the
tested subsets of size at most r. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ r : ℕ, 3 ≤ r → ∃ k : ℕ, 0 < k ∧ ∀ F : Finset ℕ,
    (∀ B ⊆ F, ∃ S ⊆ B, Set.IsDissociated (↑S : Set ℕ) ∧
      (S.card : ℝ) ≥ δ * B.card) →
    ∃ B : Fin k → Finset ℕ, (∀ i, B i ⊆ F) ∧
      (∀ n ∈ F, ∃ i, n ∈ B i) ∧
      ∀ i, ∀ T ⊆ B i, T.card ≤ r → Set.IsDissociated (↑T : Set ℕ)

/-- Uniform fully dissociated cover on weighted sets having no short
relation. Both constants are independent of the size and entries of F. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ r k : ℕ, 3 ≤ r ∧ 0 < k ∧ ∀ F : Finset ℕ,
    (∀ T ⊆ F, T.card ≤ r → Set.IsDissociated (↑T : Set ℕ)) →
    (∀ w : ℕ → ℝ, (∀ n ∈ F, 0 ≤ w n) →
      ∃ S ⊆ F, Set.IsDissociated (↑S : Set ℕ) ∧
        (∑ n ∈ S, w n) ≥ δ * (∑ n ∈ F, w n)) →
    ∃ D : Fin k → Set ℕ, (∀ i, Set.IsDissociated (D i)) ∧
      (↑F : Set ℕ) ⊆ ⋃ i, D i
end OMA.R_Erdos774_erdos_774_R1_H2_R1
end
-- STEP Erdos774.erdos_774.R1.H2.R1.H1
example : OMA.R_Erdos774_erdos_774_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos774_erdos_774_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos774.erdos_774.R1.H2.R1.H1
-- END Erdos774.erdos_774.R1.H2.R1

-- BEGIN Erdos78.erdos_78.variants.cohen.R1
section

/-! Reduce Cohen’s Ramsey graph theorem to Theorem 1.2 of arXiv:1506.04428 and a polynomial-time encoding adapter. -/

open Filter Real ComplexityTheory Erdos78

namespace OMA.R_Erdos78_erdos_78_variants_cohen_R1

/-- A uniform explicit bipartite Ramsey family, formulated as a Boolean matrix.
Every sufficiently large rectangle in the matrix contains both Boolean values. -/
def H1 : Prop :=
  ∃ D > (0 : ℝ), ∃ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ n : ℕ in atTop, ∀ A B : Finset (Fin n),
      ⌈(2 : ℝ) ^ (log (log n)) ^ D⌉₊ ≤ A.card →
      ⌈(2 : ℝ) ^ (log (log n)) ^ D⌉₊ ≤ B.card →
      ∀ b : Bool, ∃ u ∈ A, ∃ v ∈ B, f (n, u.val, v.val) = b

/-- Reading a unary dimension and sorting the two binary vertex labels
preserves polynomial-time computability under the canonical encodings. -/
def H2 : Prop :=
  ∀ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f →
    ∃ g : List Bool × ℕ × ℕ → Bool, IsPolyTime g ∧
      ∀ (s : List Bool) (u v : ℕ),
        g (s, u, v) = f (s.length, min u v, max u v)

lemma ordered_rectangles {n m k : ℕ} (s : Finset (Fin n)) (hs : s.card = m)
    (hm : 2 * k ≤ m) :
    ∃ A B : Finset (Fin n), A ⊆ s ∧ B ⊆ s ∧ A.card = k ∧ B.card = k ∧
      ∀ u ∈ A, ∀ v ∈ B, u < v := by
  let e := s.orderEmbOfFin hs
  let lo (i : Fin k) : Fin m := ⟨i.val, by have := i.isLt; omega⟩
  let hi (i : Fin k) : Fin m := ⟨k + i.val, by have := i.isLt; omega⟩
  have hlo : Function.Injective lo := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
  have hhi : Function.Injective hi := by
    intro i j h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg (fun x : Fin m => x.val) h)
  let a : Fin k ↪ Fin n := ⟨e ∘ lo, e.injective.comp hlo⟩
  let b : Fin k ↪ Fin n := ⟨e ∘ hi, e.injective.comp hhi⟩
  refine ⟨Finset.univ.map a, Finset.univ.map b, ?_, ?_, by simp, by simp, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact s.orderEmbOfFin_mem hs (lo i)
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact s.orderEmbOfFin_mem hs (hi i)
  · intro u hu v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    change e (lo i) < e (hi j)
    apply e.strictMono
    change i.val < k + j.val
    have := i.isLt
    omega

lemma doubled_ceiling_eventually (D : ℝ) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      2 * ⌈(2 : ℝ) ^ (log (log n)) ^ D⌉₊ ≤
        ⌈(2 : ℝ) ^ (log (log n)) ^ (D + 1)⌉₊ := by
  have ht : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (3 : ℝ))] with n hn
  let t := log (log (n : ℝ))
  change 3 ≤ t at hn
  have ht1 : 1 ≤ t := by linarith
  have hq : 1 ≤ t ^ D := Real.one_le_rpow ht1 hD.le
  have hx : 1 ≤ (2 : ℝ) ^ (t ^ D) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hexp : t ^ D + 2 ≤ t ^ (D + 1) := by
    rw [Real.rpow_add (by positivity) D 1, Real.rpow_one]
    calc
      t ^ D + 2 ≤ t ^ D * 3 := by linarith
      _ ≤ t ^ D * t := mul_le_mul_of_nonneg_left hn (by positivity)
  have hpow : (2 : ℝ) ^ (t ^ D) * 4 ≤ (2 : ℝ) ^ (t ^ (D + 1)) := by
    calc
      (2 : ℝ) ^ (t ^ D) * 4 = (2 : ℝ) ^ (t ^ D + 2) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num [Real.rpow_two]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (2 : ℝ) ^ (t ^ D) by positivity)
  change 2 * ⌈(2 : ℝ) ^ (t ^ D)⌉₊ ≤ ⌈(2 : ℝ) ^ (t ^ (D + 1))⌉₊
  exact_mod_cast
    (show 2 * (⌈(2 : ℝ) ^ (t ^ D)⌉₊ : ℝ) ≤ (⌈(2 : ℝ) ^ (t ^ (D + 1))⌉₊ : ℝ) by
      calc
        _ ≤ (2 : ℝ) ^ (t ^ D) * 4 := by linarith
        _ ≤ _ := hpow.trans (Nat.le_ceil _))
end OMA.R_Erdos78_erdos_78_variants_cohen_R1
end
-- STEP Erdos78.erdos_78.variants.cohen.R1.H2
example : OMA.R_Erdos78_erdos_78_variants_cohen_R1.H2 := by
  unfold OMA.R_Erdos78_erdos_78_variants_cohen_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos78.erdos_78.variants.cohen.R1.H2
-- END Erdos78.erdos_78.variants.cohen.R1

-- BEGIN Erdos78.erdos_78.variants.li.R1
section

/-! Xin Li's two-source disperser on w-bit strings hits both colors on
rectangles whose sides have cardinality polynomial in w (arXiv:2303.06802).
Embed arbitrary vertex sets into the next binary cube and orient each queried
edge by its smaller endpoint. The ordered splitting lemma and final clique
argument follow the project's earlier reduction for the Cohen variant. -/
open Filter Real ComplexityTheory Erdos78

namespace OMA.R_Erdos78_erdos_78_variants_li_R1

def H1 : Prop :=
  ∃ D : ℕ, ∃ f : List Bool × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ w : ℕ in atTop, ∀ A B : Finset ℕ,
      (∀ a ∈ A, a < 2^w) → (∀ b ∈ B, b < 2^w) →
      w^D ≤ A.card → w^D ≤ B.card →
      ∀ c : Bool, ∃ u ∈ A, ∃ v ∈ B, f (List.replicate w true,u,v) = c

def H2 : Prop :=
  ∀ f : List Bool × ℕ × ℕ → Bool, IsPolyTime f →
    ∃ g : List Bool × ℕ × ℕ → Bool, IsPolyTime g ∧ ∀ s u v,
      g (s,u,v) = f (List.replicate (Nat.log 2 s.length + 1) true, min u v, max u v)

lemma ordered_rectangles {n m k : ℕ} (s : Finset (Fin n)) (hs : s.card = m)
    (hm : 2 * k ≤ m) :
    ∃ A B : Finset (Fin n), A ⊆ s ∧ B ⊆ s ∧ A.card = k ∧ B.card = k ∧
      ∀ u ∈ A, ∀ v ∈ B, u < v := by
  let e := s.orderEmbOfFin hs
  let lo (i : Fin k) : Fin m := ⟨i.val, by have := i.isLt; omega⟩
  let hi (i : Fin k) : Fin m := ⟨k + i.val, by have := i.isLt; omega⟩
  have hlo : Function.Injective lo := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
  have hhi : Function.Injective hi := by
    intro i j h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg (fun x : Fin m => x.val) h)
  let a : Fin k ↪ Fin n := ⟨e ∘ lo, e.injective.comp hlo⟩
  let b : Fin k ↪ Fin n := ⟨e ∘ hi, e.injective.comp hhi⟩
  refine ⟨Finset.univ.map a, Finset.univ.map b, ?_, ?_, by simp, by simp, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact s.orderEmbOfFin_mem hs (lo i)
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact s.orderEmbOfFin_mem hs (hi i)
  · intro u hu v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    change e (lo i) < e (hi j)
    apply e.strictMono
    change i.val < k + j.val
    have := i.isLt
    omega


lemma threshold (D : ℕ) : ∀ᶠ n : ℕ in atTop,
    2 * (Nat.log 2 n + 1)^D ≤ ⌈(log n) ^ ((2*D+1:ℕ):ℝ)⌉₊ := by
  have grow : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually_ge_atTop (max 2 (1 / log 2 + 1))] with n hn
  let L := log (n:ℝ)
  have hL : 2 ≤ L := (le_max_left ..).trans hn
  have hlarge : 1 / log 2 + 1 ≤ L := (le_max_right ..).trans hn
  have hlog := Real.natLog_le_logb n 2
  have hw : (Nat.log 2 n : ℝ) ≤ L * (1 / log 2) := by simpa [Real.logb,L,div_eq_mul_inv] using hlog
  have hs : (Nat.log 2 n : ℝ) + 1 ≤ L^2 := by
    nlinarith [mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr hlarge)]
  rw [Real.rpow_natCast]
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  change 2 * ((Nat.log 2 n : ℝ) + 1)^D ≤ L^(2*D+1)
  rw [pow_succ, pow_mul]
  calc
    _ ≤ 2 * (L^2)^D := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ (L^2)^D by positivity)]
end OMA.R_Erdos78_erdos_78_variants_li_R1
end
-- STEP Erdos78.erdos_78.variants.li.R1.H2
example : OMA.R_Erdos78_erdos_78_variants_li_R1.H2 := by
  unfold OMA.R_Erdos78_erdos_78_variants_li_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos78.erdos_78.variants.li.R1.H2
-- END Erdos78.erdos_78.variants.li.R1

-- BEGIN Erdos78.erdos_78.variants.li.R2
section

/-!
Li's sumset extractor (Theorem 1.7, arXiv 2303.06802) gives a symmetric
alternative to the ordered bipartite construction. The two sources here
are independent uniform draws from the same finite set. Each diagonal
pair has XOR zero, but the whole diagonal has only m of the m² draws.
-/
namespace OMA.R_Erdos78_erdos_78_variants_li_R2
open Erdos78 ComplexityTheory Filter Finset Real
open scoped Classical

/-- A colour occupying at least a quarter of the square must occur off the
diagonal once the set has more than four elements. -/
private theorem outsideDiagonal (S : Finset ℕ) (F : ℕ → Bool) (c : Bool)
    (hs : 4 < S.card)
    (many : S.card^2 ≤ 4*((S ×ˢ S).filter (fun z => F (z.1 ^^^ z.2) = c)).card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ F (u ^^^ v) = c := by
  by_contra no
  have sub : ((S ×ˢ S).filter (fun z => F (z.1 ^^^ z.2) = c)) ⊆ S.diag := by
    intro z h
    obtain ⟨mem,col⟩ := mem_filter.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp mem
    apply mem_diag.mpr
    exact ⟨hu,by by_contra ne; exact no ⟨z.1,hu,z.2,hv,ne,col⟩⟩
  have small := card_le_card sub
  rw [diag_card] at small
  have strict := Nat.mul_lt_mul_of_pos_right hs (by omega : 0 < S.card)
  rw [pow_two] at many
  omega

/-- Passing from binary width to a natural logarithm costs one exponent. -/
private theorem widthBound (D : ℕ) : ∀ᶠ n : ℕ in atTop,
    let m := ⌈(log (n : ℝ))^((D+1 : ℕ) : ℝ)⌉₊
    (Nat.log 2 n+1)^D ≤ m ∧ 4 < m := by
  let K : ℝ := 1 / log 2 + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have eg : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eg.eventually_ge_atTop (max 5 (K^D))] with n hn
  let L := log (n:ℝ)
  have five : 5 ≤ L := (le_max_left ..).trans hn
  have kd : K^D ≤ L := (le_max_right ..).trans hn
  have lp : 0 ≤ L := by linarith
  have logBound : (Nat.log 2 n : ℝ) ≤ L * (1 / log 2) := by
    simpa [L,Real.logb,div_eq_mul_inv] using Real.natLog_le_logb n 2
  have width : (Nat.log 2 n : ℝ)+1 ≤ K*L := by dsimp [K]; linarith
  have est : ((Nat.log 2 n : ℝ)+1)^D ≤ L^(D+1) := calc
    _ ≤ (K*L)^D := pow_le_pow_left₀ (by positivity) width D
    _ = K^D * L^D := mul_pow .. 
    _ ≤ L * L^D := mul_le_mul_of_nonneg_right kd (pow_nonneg lp _)
    _ = L^(D+1) := by rw [pow_succ,mul_comm]
  have one : 1 ≤ L^D := one_le_pow₀ (by linarith) 
  have five' : 5 ≤ L^(D+1) := by
    rw [pow_succ]
    nlinarith only [five,mul_nonneg (sub_nonneg.mpr one) lp]
  rw [Real.rpow_natCast]
  constructor
  · apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    exact est.trans (Nat.le_ceil _)
  · have h : (5:ℝ) ≤ (⌈L^(D+1)⌉₊:ℝ) := five'.trans (Nat.le_ceil _)
    exact_mod_cast h

/-- A weak flat-source specialization of Li's one-input sumset extractor.
Uniform ordered pairs are sampled with replacement, so repeated sums have
their correct multiplicities. -/
def H1 : Prop := ∃ D : ℕ, ∃ f : List Bool × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ w : ℕ in atTop, ∀ S : Finset ℕ, (∀ a ∈ S, a < 2^w) → w^D ≤ S.card →
      ∀ c : Bool, S.card^2 ≤ 4*((S ×ˢ S).filter (fun z =>
        f (List.replicate w true,z.1 ^^^ z.2) = c)).card

/-- Polynomial-time preprocessing for the unary graph encoding: present the
bit width and the bitwise XOR of the two vertex labels to a one-input evaluator. -/
def H2 : Prop := ∀ f : List Bool × ℕ → Bool, IsPolyTime f →
    ∃ g : List Bool × ℕ × ℕ → Bool, IsPolyTime g ∧ ∀ s u v,
      g (s,u,v) = f (List.replicate (Nat.log 2 s.length + 1) true,u ^^^ v)
end OMA.R_Erdos78_erdos_78_variants_li_R2
end
-- STEP Erdos78.erdos_78.variants.li.R2.H2
example : OMA.R_Erdos78_erdos_78_variants_li_R2.H2 := by
  unfold OMA.R_Erdos78_erdos_78_variants_li_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos78.erdos_78.variants.li.R2.H2
-- END Erdos78.erdos_78.variants.li.R2

-- BEGIN Erdos78.erdos_78.variants.li_strongly_explicit.R1
section

/-! Li's rectangle property gives an ordinary Ramsey graph after
ordering each adjacency query. An ordered split of a homogeneous set
loses a factor of two, absorbed by increasing the logarithmic exponent. -/

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1

open Erdos78 SimpleGraph Finset Filter Real ComplexityTheory

private theorem ordered_halves {n r : ℕ} (S : Finset (Fin n)) (hs : S.card = r + r) :
    ∃ A B : Finset (Fin n), A.card = r ∧ B.card = r ∧ A ⊆ S ∧ B ⊆ S ∧
      ∀ x ∈ A, ∀ y ∈ B, x < y := by
  let f := S.orderEmbOfFin hs
  let a : Fin r ↪ Fin n := (Fin.castLEEmb (Nat.le_add_right r r)).trans f.toEmbedding
  let b : Fin r ↪ Fin n := (Fin.natAddEmb r).trans f.toEmbedding
  refine ⟨univ.map a, univ.map b, by simp, by simp, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact S.orderEmbOfFin_mem hs _
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact S.orderEmbOfFin_mem hs _
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp hy
    apply f.strictMono
    change i.val < r + j.val
    omega

private theorem ceiling_bound {t : ℝ} (ht : 4 ≤ t) (C : ℕ) :
    ⌈t ^ C⌉₊ + ⌈t ^ C⌉₊ ≤ ⌈t ^ (C + 1)⌉₊ := by
  have hpow : 1 ≤ t ^ C := one_le_pow₀ (show 1 ≤ t by linarith)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ t ^ C by linarith)
  have hscale : 4 * t ^ C ≤ t ^ (C + 1) := by
    rw [pow_succ, mul_comm 4]
    exact mul_le_mul_of_nonneg_left ht (by linarith)
  have hle : ((⌈t ^ C⌉₊ : ℕ) : ℝ) + ((⌈t ^ C⌉₊ : ℕ) : ℝ) ≤ t ^ (C + 1) := by
    linarith
  exact_mod_cast hle.trans (Nat.le_ceil (t ^ (C + 1)))

/-- The uniform two-source property on ordered rectangles of polylogarithmic size. -/
def H1 : Prop :=
  ∃ C : ℕ, ∃ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ n : ℕ in atTop, ∀ A B : Finset (Fin n),
      A.card = ⌈(log n) ^ C⌉₊ → B.card = ⌈(log n) ^ C⌉₊ →
      (∀ x ∈ A, ∀ y ∈ B, x < y) →
        ∀ v : Bool, ∃ x ∈ A, ∃ y ∈ B, f (n, x.val, y.val) = v

/-- In the binary-input complexity model, discarding a query in the wrong
order preserves the polynomial time bound. -/
def H2 : Prop :=
  ∀ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f →
    IsPolyTime (fun x : ℕ × ℕ × ℕ ↦ if x.2.1 < x.2.2 then f x else false)
end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1
end
-- STEP Erdos78.erdos_78.variants.li_strongly_explicit.R1.H2
example : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1.H2 := by
  unfold OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos78.erdos_78.variants.li_strongly_explicit.R1.H2
-- END Erdos78.erdos_78.variants.li_strongly_explicit.R1

-- BEGIN Erdos78.erdos_78.variants.little_o_sqrt.R1
section

/-! # A finite base graph and its hexadecimal lexicographic powers -/
-- Credit: @steveDOTdigital
namespace OMA.R_Erdos78_erdos_78_variants_little_o_sqrt_R1
open Erdos78 Filter ComplexityTheory
open scoped Asymptotics

-- The first unequal hexadecimal digits decide adjacency using quadratic residues modulo 17.
def H1 : Prop := ∃ color : ℕ → ℕ → Bool,
    IsPolyTime (fun p : List Bool × ℕ × ℕ => color p.2.1 p.2.2) ∧
    ∀ u v : ℕ, color u v =
      (if u = v then false else if u%16 = v%16 then color (u/16) (v/16)
       else decide (((u%16+17-v%16)%17) ∈ ([1,2,4,8,9,13,15,16] : List ℕ)))

-- In each digit, a homogeneous set occupies at most three of the sixteen classes.
def H2 : Prop := ∀ color : ℕ → ℕ → Bool,
    (∀ u v : ℕ, color u v =
      (if u = v then false else if u%16 = v%16 then color (u/16) (v/16)
       else decide (((u%16+17-v%16)%17) ∈ ([1,2,4,8,9,13,15,16] : List ℕ)))) →
    ∀ d n : ℕ, n ≤ 16^d →
      NoHomogeneousSet (explicitGraph (fun p => color p.2.1 p.2.2) n) (3^d+1)

-- The digit bound grows strictly more slowly than the square root of the graph order.
def H3 : Prop := ∃ f : ℕ → ℝ, f =o[atTop] (fun n ↦ Real.sqrt (n : ℝ)) ∧
    ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, n ≤ 16^d ∧ 3^d+1 ≤ ⌈f n⌉₊
end OMA.R_Erdos78_erdos_78_variants_little_o_sqrt_R1
end
-- STEP Erdos78.erdos_78.variants.little_o_sqrt.R1.H1
example : OMA.R_Erdos78_erdos_78_variants_little_o_sqrt_R1.H1 := by
  unfold OMA.R_Erdos78_erdos_78_variants_little_o_sqrt_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos78.erdos_78.variants.little_o_sqrt.R1.H1
-- STEP Erdos78.erdos_78.variants.little_o_sqrt.R1.H2
example : OMA.R_Erdos78_erdos_78_variants_little_o_sqrt_R1.H2 := by
  unfold OMA.R_Erdos78_erdos_78_variants_little_o_sqrt_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos78.erdos_78.variants.little_o_sqrt.R1.H2
-- STEP Erdos78.erdos_78.variants.little_o_sqrt.R1.H3
example : OMA.R_Erdos78_erdos_78_variants_little_o_sqrt_R1.H3 := by
  unfold OMA.R_Erdos78_erdos_78_variants_little_o_sqrt_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos78.erdos_78.variants.little_o_sqrt.R1.H3
-- END Erdos78.erdos_78.variants.little_o_sqrt.R1

-- BEGIN Erdos78.erdos_78.variants.strongly_explicit.R1
section
-- Reduction Erdos78.erdos_78.variants.strongly_explicit.R1
-- Credit: @adammcarter
-- H1 (open core): the same statement, but only for graph sizes that are powers of two.
-- H2 (engineering): feeding one poly-time map into another stays poly-time (for these types).
-- H3 (engineering): rounding the vertex count up to the next power of two is poly-time.
-- main: H1, H2 and H3 together give the full strongly explicit statement. A graph on n vertices
-- is read off as the first n vertices of the graph on the next power of two above n.
namespace OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1
open Filter Real ComplexityTheory Erdos78

-- H1 (OPEN core): the target restricted to graph sizes that are powers of two.
def H1 : Prop := ∃ c > (0 : ℝ), ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧
  ∀ᶠ k : ℕ in atTop, NoHomogeneousSet (stronglyExplicitGraph adj (2 ^ k)) ⌈c * k⌉₊
-- H2 (true, engineering): composition of poly-time maps, for these types.
def H2 : Prop := ∀ (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) (g : ℕ × ℕ × ℕ → Bool),
  IsPolyTime f → IsPolyTime g → IsPolyTime (g ∘ f)
-- H3 (true, engineering): padding the vertex count up to the next power of two is poly-time.
def H3 : Prop := IsPolyTime (fun x : ℕ × ℕ × ℕ => ((2 : ℕ) ^ Nat.size x.1, x.2))

/-- The graph for n with the padded oracle embeds into the graph for a larger size N. -/
theorem padEmb (adj : ℕ × ℕ × ℕ → Bool) (n N : ℕ) (h : n ≤ N) :
    Nonempty (SimpleGraph.Embedding
      (SimpleGraph.fromRel fun u v : Fin n => adj (N, (u : ℕ), (v : ℕ)))
      (stronglyExplicitGraph adj N)) :=
  ⟨{ toEmbedding := Fin.castLEEmb h
     map_rel_iff' := by
       intro a b
       simp [stronglyExplicitGraph, SimpleGraph.fromRel_adj, Fin.ext_iff] }⟩

theorem noHom_transfer (adj : ℕ × ℕ × ℕ → Bool) (n N m : ℕ) (h : n ≤ N)
    (H : NoHomogeneousSet (stronglyExplicitGraph adj N) m) :
    NoHomogeneousSet
      (SimpleGraph.fromRel fun u v : Fin n => adj (N, (u : ℕ), (v : ℕ))) m := by
  obtain ⟨h1, h2⟩ := H
  obtain ⟨e⟩ := padEmb adj n N h
  exact ⟨h1.comap ⟨e.toCopy⟩, h2.comap ⟨(SimpleGraph.Embedding.complEquiv e).toCopy⟩⟩

theorem size_le_log (n : ℕ) (hn : 2 ≤ n) :
    (Nat.size n : ℝ) ≤ 2 * Real.log n / Real.log 2 := by
  have hs : 0 < Nat.size n := Nat.size_pos.2 (by omega)
  have hp : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.1 (by omega)
  have hpR : (2 : ℝ) ^ (Nat.size n - 1) ≤ (n : ℝ) := by exact_mod_cast hp
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : ((Nat.size n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpR
  have hn2 : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hcast : ((Nat.size n - 1 : ℕ) : ℝ) = (Nat.size n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at hlog
  rw [le_div_iff₀ hl2]
  nlinarith
end OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1
end
-- STEP Erdos78.erdos_78.variants.strongly_explicit.R1.H2
example : OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1.H2 := by
  unfold OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos78.erdos_78.variants.strongly_explicit.R1.H2
-- STEP Erdos78.erdos_78.variants.strongly_explicit.R1.H3
example : OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1.H3 := by
  unfold OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos78.erdos_78.variants.strongly_explicit.R1.H3
-- END Erdos78.erdos_78.variants.strongly_explicit.R1

-- BEGIN Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2
section
namespace OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2
open Filter Real ComplexityTheory Erdos78

-- Reduction Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2 (range avoidance route)
-- Source of the idea: O. Korten, The Hardest Explicit Construction (FOCS 2021), Theorem 4 and
-- Corollary 1: strongly explicit O(log n)-Ramsey graphs reduce to range avoidance. A graph on
-- 2^k vertices is described by a short seed; every seed whose graph has a large clique or
-- independent set can be written down with fewer bits, so it lies in the range of a fixed
-- poly-time compression map. Any seed outside that range is a Ramsey graph.
-- H1 (OPEN core): poly-time range avoidance for UNIFORM poly-time maps: for every poly-time map
--   f and every polynomial length A = p(n) + 1 there is a poly-time g such that, for all large n,
--   g(2^n) is a string of A^3 bits that is not f(2^n, x) for any x of at most A^3 - A bits
--   (so the map stretches its input by the cube root of the output length). This is the
--   question studied by Korten-Santhanam (ECCC TR25-104, Question 1 and 2), Ren-Santhanam-Wang
--   (FOCS 2022) and Ilango-Li-Williams (STOC 2023). Only the uniform version is
--   used: range avoidance for arbitrary circuits is believed to be hard.
-- H2 (true, pure construction): there is a poly-time seeded graph family dec and a poly-time
--   compression map cmp such that every seed outside the range of cmp gives a graph on 2^k
--   vertices with no clique and no independent set of size c*k.
-- H3 (true, engineering): feeding the output of one poly-time map into another, next to the
--   original input, stays poly-time.
-- The step follows from H1, H2 and H3: the oracle first computes the seed g(2^k), then decodes.

/-- H1 (OPEN core): polynomial-time range avoidance for uniform polynomial-time maps, with
stretch from A^3 - A bits to A^3 bits, where A = p(n) + 1 for an arbitrary polynomial p. -/
def H1 : Prop := ∀ f : ℕ × ℕ → ℕ, IsPolyTime f → ∀ p : Polynomial ℕ, ∃ g : ℕ → ℕ, IsPolyTime g ∧
  ∀ᶠ n : ℕ in atTop, g (2 ^ n) < 2 ^ ((p.eval n + 1) ^ 3) ∧
    ∀ x : ℕ, x < 2 ^ ((p.eval n + 1) ^ 3 - (p.eval n + 1)) → f (2 ^ n, x) ≠ g (2 ^ n)

/-- H2 (true): a poly-time seeded family of graphs on 2^k vertices together with a poly-time
compression map whose range contains every seed with a clique or independent set of size c*k. -/
def H2 : Prop := ∃ c > (0 : ℝ), ∃ p : Polynomial ℕ, ∃ dec : ℕ × ℕ × ℕ × ℕ → Bool,
  ∃ cmp : ℕ × ℕ → ℕ, IsPolyTime dec ∧ IsPolyTime cmp ∧
  ∀ᶠ k : ℕ in atTop, ∀ s : ℕ, s < 2 ^ ((p.eval k + 1) ^ 3) →
    (∀ x : ℕ, x < 2 ^ ((p.eval k + 1) ^ 3 - (p.eval k + 1)) → cmp (2 ^ k, x) ≠ s) →
    NoHomogeneousSet
      (SimpleGraph.fromRel fun u v : Fin (2 ^ k) => dec (s, 2 ^ k, (u : ℕ), (v : ℕ))) ⌈c * k⌉₊

/-- H3 (true, engineering): pairing the output of a poly-time map with its input and feeding
the result to a poly-time map is poly-time. -/
def H3 : Prop := ∀ (g : ℕ → ℕ) (dec : ℕ × ℕ × ℕ × ℕ → Bool), IsPolyTime g → IsPolyTime dec →
  IsPolyTime (fun x : ℕ × ℕ × ℕ => dec (g x.1, x))
end OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2
end
-- STEP Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2.H2
example : OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2.H2 := by
  unfold OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2.H2
-- STEP Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2.H3
example : OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2.H3 := by
  unfold OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2.H3
-- END Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2

-- BEGIN Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2.H1.R1
section

/-!
A deterministic constant-factor comparison of two tuple counts suffices for
uniform range avoidance. At each output prefix, let c and d be the numbers
of preimages in its children. Counts of ordered k-tuples are c^k and d^k.
Even a factor-four error in picking the lighter tuple bucket still decreases
the preimage mass fast enough when k = 2*A^2+1, where the stretch is A and
the output length is A^3. The prefix walk makes exactly A^3 adaptive queries.
-/

namespace OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2_H1_R1

open Finset Filter ComplexityTheory

/-- Deterministically compare the two polynomial-length tuple populations
at each dyadic split, up to a factor of four. Ordinary factor-two estimates
of both counts suffice by choosing the smaller estimate. -/
def H1 : Prop := ∀ f : ℕ × ℕ → ℕ, IsPolyTime f → ∀ p : Polynomial ℕ,
  ∃ b : ℕ × ℕ × ℕ → Bool, IsPolyTime b ∧ ∀ᶠ n : ℕ in atTop,
    let A := p.eval n + 1
    let B := 2^(A^3-A)
    let k := 2*A^2+1
    ∀ h < A^3, ∀ j : ℕ,
      let q := b (2^n,h,j)
      let count := fun (v : Bool) =>
        ((range B).filter fun x => f (2^n,x) / 2^h = 2*j+Bool.toNat v).card
      (count q)^k ≤ 4*(count (!q))^k

/-- Closure under a polynomial-length loop appending oracle bits. The loop
counter and every prefix have polynomial bit length in the original input. -/
def H2 : Prop := ∀ (b : ℕ × ℕ × ℕ → Bool) (p : Polynomial ℕ), IsPolyTime b →
  IsPolyTime (fun t : ℕ =>
    Nat.rec (motive := fun _ => ℕ → ℕ) id
      (fun h prev j => prev (2*j+Bool.toNat (b (t,h,j)))) ((p.eval t.log2+1)^3) 0)
end OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2_H1_R1
end
-- STEP Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2.H1.R1.H2
example : OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2_H1_R1.H2 := by
  unfold OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2.H1.R1.H2
-- END Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2.H1.R1

-- BEGIN Erdos782.erdos_782.parts.ii.R1
section

/-!
# Erdős Problem 782 (ii): split off the Hilbert cubes of dimension at most 3

Squares containing Hilbert cubes of dimension at most 3 is known: dimensions 0, 1 and 2 are
elementary, and Bremner, Elsholtz and Ulas [BEU26] showed that there are infinitely many
Hilbert cubes of dimension 3 in the squares (a single explicit cube suffices here). H1 records
these dimensions; H2 is the open part, dimension at least 4, where Solymosi conjectured the
answer is no.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos782_erdos_782_parts_ii_R1

open Erdos782

/-- Hilbert cubes of squares exist in every dimension d ≤ 3. -/
def H1 : Prop :=
  ∀ d : ℕ, d ≤ 3 → ∃ (a : ℤ) (b : Fin d → ℤ),
    (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n}

/-- Hilbert cubes of squares exist in every dimension d ≥ 4. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∃ (a : ℤ) (b : Fin d → ℤ),
    (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n}
end OMA.R_Erdos782_erdos_782_parts_ii_R1
end
-- STEP Erdos782.erdos_782.parts.ii.R1.H1
example : OMA.R_Erdos782_erdos_782_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos782_erdos_782_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos782.erdos_782.parts.ii.R1.H1
-- END Erdos782.erdos_782.parts.ii.R1

-- BEGIN Erdos786.erdos_786.parts.i.R1
section

-- Reduction Erdos786.erdos_786.parts.i.R1 of Erdős Problem 786 — i
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ Cauchy-density and disjoint-product reduction of Erdős Problem 786 (i)

For every `ε ∈ (0, 1]`:
1. Discretizing `ε` to `1 / k` (`k ≥ 1`) and requiring lower density `≥ 1 - 1 / (2 * k) > 1 - ε`
   together with the pure-`ℕ` cleared-denominator Cauchy condition on `c N = ((range N).filter (· ∈ A)).card`
   synthesizes a unique limit density `δ > 1 - ε` with `A.HasDensity δ` by Cauchy completeness of `ℝ`.
2. Since `0 ∉ A`, cancelling common factors `a ∩ b` reduces `A.IsMulCardSet` to checking equal
   products only on **disjoint** finite subsets `Disjoint a b`.

This eliminates `ε`, `∃ δ : ℝ`, `HasDensity`, `Tendsto`, `ℝ`, and common factors in `IsMulCardSet`.
-/

namespace OMA.R_Erdos786_erdos_786_parts_i_R1

open Erdos786
open scoped Classical

/-- Bridge: Cauchy completeness for `partialDensity` and `a ∩ b` factor cancellation reduce
`Erdos786.erdos_786.parts.i` to a pure-`ℕ` counting and disjoint-product statement. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ A : Set ℕ, 0 ∉ A ∧
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (2 * k - 1) * N ≤ 2 * k * ((Finset.range N).filter (· ∈ A)).card) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ M : ℕ, N₀ ≤ M → ∀ N : ℕ, N₀ ≤ N →
      m * ((Finset.range M).filter (· ∈ A)).card * N ≤
        m * ((Finset.range N).filter (· ∈ A)).card * M + M * N) ∧
    (∀ a b : Finset ℕ, (a : Set ℕ) ⊆ A → (b : Set ℕ) ⊆ A → Disjoint a b →
      a.prod id = b.prod id → a.card = b.card)) →
  ∀ ε > (0 : ℝ), ε ≤ 1 →
    ∃ (A : Set ℕ) (δ : ℝ), 0 ∉ A ∧ 1 - ε < δ ∧ A.HasDensity δ ∧ A.IsMulCardSet

/-- Open core: for every `k ≥ 1`, there exists `A ⊆ ℕ \ {0}` whose prefix counts
`c N = |A ∩ [0, N)|` satisfy `2k * c N ≥ (2k - 1) * N` eventually, the pure-`ℕ` Cauchy condition
`m * c M * N ≤ m * c N * M + M * N`, and equal products only for disjoint subsets of equal size. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ A : Set ℕ, 0 ∉ A ∧
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (2 * k - 1) * N ≤ 2 * k * ((Finset.range N).filter (· ∈ A)).card) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ M : ℕ, N₀ ≤ M → ∀ N : ℕ, N₀ ≤ N →
      m * ((Finset.range M).filter (· ∈ A)).card * N ≤
        m * ((Finset.range N).filter (· ∈ A)).card * M + M * N) ∧
    (∀ a b : Finset ℕ, (a : Set ℕ) ⊆ A → (b : Set ℕ) ⊆ A → Disjoint a b →
      a.prod id = b.prod id → a.card = b.card)
end OMA.R_Erdos786_erdos_786_parts_i_R1
end
-- STEP Erdos786.erdos_786.parts.i.R1.H1
example : OMA.R_Erdos786_erdos_786_parts_i_R1.H1 := by
  unfold OMA.R_Erdos786_erdos_786_parts_i_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos786.erdos_786.parts.i.R1.H1
-- END Erdos786.erdos_786.parts.i.R1

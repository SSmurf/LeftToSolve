import OMAStatements.S_mo_488858
import Mathlib

namespace OMA.S_mo_488858.Proof

/-- A space with a point `p` whose neighbourhoods are cofinite, all other points isolated, and
uncountably many points satisfies WLLPO. -/
lemma wllpo (X : Type) [TopologicalSpace X] (p : X)
    (hiso : ∀ x, x ≠ p → IsOpen ({x} : Set X))
    (hnb : ∀ s : Set X, IsOpen s → p ∈ s → sᶜ.Finite)
    (hunc : ¬ (Set.univ : Set X).Countable) : WLLPO X := by
  intro U hU f
  rw [Set.eq_empty_iff_forall_notMem]
  rintro q ⟨⟨hq1, hq2⟩, hq3⟩
  have iso : ∀ (S : Set U) (y : U), (y : X) ≠ p → y ∈ closure S → y ∈ S := by
    intro S y hyp hy
    have ho : IsOpen ({y} : Set U) := by
      have h1 : IsOpen (Subtype.val ⁻¹' ({(y : X)} : Set X) : Set U) :=
        (hiso y hyp).preimage continuous_subtype_val
      have h2 : (Subtype.val ⁻¹' ({(y : X)} : Set X) : Set U) = {y} := by
        ext z
        simp [Subtype.ext_iff]
      rwa [h2] at h1
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hy {y} ho rfl
    rw [Set.mem_singleton_iff.1 hz1] at hz2
    exact hz2
  by_cases hqp : (q : X) = p
  · have h1 : f q ≤ 0 := closure_lt_subset_le f.continuous continuous_const hq1
    have h2 : 0 ≤ f q := closure_lt_subset_le continuous_const f.continuous hq2
    have h0 : f q = 0 := le_antisymm h1 h2
    have cof : ∀ O : Set U, IsOpen O → q ∈ O → (Oᶜ).Finite := by
      intro O hO hqO
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hO
      have hfin := hnb V hV (hqp ▸ hqO)
      exact hfin.preimage Subtype.val_injective.injOn
    have hc : {x : U | f x ≠ 0}.Countable := by
      have hsub : {x : U | f x ≠ 0} ⊆ ⋃ n : ℕ, {x : U | |f x| < 1 / ((n : ℝ) + 1)}ᶜ := by
        intro x hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
        exact Set.mem_iUnion.2 ⟨n, fun h => absurd hn (not_lt.2 (le_of_lt h))⟩
      refine (Set.countable_iUnion fun n => ?_).mono hsub
      refine (cof _ ?_ ?_).countable
      · exact isOpen_lt (continuous_abs.comp f.continuous) continuous_const
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        simpa [h0] using hpos
    have hcl : closure {x : U | f x ≠ 0} ⊆ {x : U | f x ≠ 0} ∪ {q} := by
      intro y hy
      by_cases hyq : y = q
      · right
        exact hyq
      · left
        exact iso _ y (fun h => hyq (Subtype.ext (h.trans hqp.symm))) hy
    have hint : (interior (closure {x : U | f x ≠ 0})).Countable :=
      ((hc.union (Set.countable_singleton q)).mono hcl).mono interior_subset
    have hfin := cof _ isOpen_interior hq3
    have hUc : (Set.univ : Set U).Countable := by
      rw [← Set.union_compl_self (interior (closure {x : U | f x ≠ 0}))]
      exact hint.union hfin.countable
    have hUfin : (Uᶜ).Finite := hnb U hU (hqp ▸ q.2)
    apply hunc
    have huniv : (Set.univ : Set X) = Subtype.val '' (Set.univ : Set U) ∪ Uᶜ := by
      rw [Set.image_univ, Subtype.range_coe, Set.union_compl_self]
    rw [huniv]
    exact (hUc.image _).union hUfin.countable
  · have h1 : f q < 0 := iso {x : U | f x < 0} q hqp hq1
    have h2 : 0 < f q := iso {x : U | 0 < f x} q hqp hq2
    exact absurd h1 (not_lt.2 (le_of_lt h2))

/-- A continuous function that is negative arbitrarily close to `p` and positive arbitrarily
close to `p` refutes LLPO. -/
lemma not_llpo (X : Type) [TopologicalSpace X] (p : X) (g : X → ℝ) (hg : Continuous g)
    (hneg : p ∈ closure {x | g x < 0}) (hpos : p ∈ closure {x | 0 < g x}) : ¬ LLPO X := by
  intro h
  have h1 := h Set.univ isOpen_univ ⟨fun q => g q, hg.comp continuous_subtype_val⟩
  have hmem : (⟨p, Set.mem_univ p⟩ : (Set.univ : Set X)) ∈ (∅ : Set (Set.univ : Set X)) := by
    rw [← h1]
    refine ⟨?_, ?_⟩
    · rw [closure_subtype]
      have e : (Subtype.val '' {x : (Set.univ : Set X) | g x < 0}) = {x | g x < 0} := by
        ext x
        simp
      rw [ContinuousMap.coe_mk, e]
      exact hneg
    · rw [closure_subtype]
      have e : (Subtype.val '' {x : (Set.univ : Set X) | 0 < g x}) = {x | 0 < g x} := by
        ext x
        simp
      rw [ContinuousMap.coe_mk, e]
      exact hpos
  exact hmem

/-- The one-point compactification of the discrete space `ℝ`. -/
abbrev top : TopologicalSpace (Option ℝ) where
  IsOpen s := none ∈ s → sᶜ.Finite
  isOpen_univ := fun _ => by simp
  isOpen_inter := fun s t hs ht h => by
    rw [Set.compl_inter]
    exact (hs h.1).union (ht h.2)
  isOpen_sUnion := fun S hS h => by
    obtain ⟨t, ht, hnt⟩ := h
    exact (hS t ht hnt).subset (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem ht))

/-- `1 / k` at the integers `k`, zero elsewhere. -/
noncomputable def g : Option ℝ → ℝ
  | none => 0
  | some r => if (⌊r⌋ : ℝ) = r then 1 / r else 0

lemma g_int (k : ℤ) : g (some (k : ℝ)) = 1 / (k : ℝ) := by
  simp [g]

lemma g_cont : @Continuous (Option ℝ) ℝ top _ g := by
  let _ : TopologicalSpace (Option ℝ) := top
  rw [continuous_def]
  intro s hs h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs (g none) h0
  have hsub : (g ⁻¹' s)ᶜ ⊆ (fun k : ℤ => some (k : ℝ)) '' Set.Icc (-⌈1 / ε⌉) ⌈1 / ε⌉ := by
    intro x hx
    have hx' : ε ≤ |g x| := by
      by_contra hlt
      apply hx
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      simpa [g] using not_le.1 hlt
    cases x with
    | none => simp [g] at hx'; linarith
    | some r =>
      by_cases hr : (⌊r⌋ : ℝ) = r
      · refine ⟨⌊r⌋, ?_, congrArg some hr⟩
        have hgr : g (some r) = 1 / r := by simp [g, hr]
        rw [hgr, abs_div, abs_one] at hx'
        have hr0 : 0 < |r| := by
          by_contra h
          have : |r| = 0 := le_antisymm (not_lt.1 h) (abs_nonneg r)
          rw [this, div_zero] at hx'
          linarith
        have h1 : |r| ≤ 1 / ε := by
          rw [le_div_iff₀ hε]
          have := (le_div_iff₀ hr0).1 hx'
          linarith
        have h2 : |r| ≤ (⌈1 / ε⌉ : ℝ) := h1.trans (Int.le_ceil _)
        rw [abs_le, ← hr] at h2
        constructor
        · exact_mod_cast h2.1
        · exact_mod_cast h2.2
      · simp [g, hr] at hx'
        linarith
  exact ((Set.finite_Icc _ _).image _).subset hsub

lemma g_closure (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    @closure (Option ℝ) top {x | 0 < (σ : ℝ) * g x} none := by
  let _ : TopologicalSpace (Option ℝ) := top
  change none ∈ closure {x | 0 < (σ : ℝ) * g x}
  rw [mem_closure_iff]
  intro o ho hno
  have hfin : oᶜ.Finite := ho hno
  have hinj : Function.Injective (fun n : ℕ => (some ((σ * ((n : ℤ) + 1) : ℤ) : ℝ) : Option ℝ)) := by
    intro a b hab
    have h1 : ((σ * ((a : ℤ) + 1) : ℤ) : ℝ) = ((σ * ((b : ℤ) + 1) : ℤ) : ℝ) := Option.some.inj hab
    have h2 : σ * ((a : ℤ) + 1) = σ * ((b : ℤ) + 1) := by exact_mod_cast h1
    rcases hσ with rfl | rfl <;> omega
  obtain ⟨x, ⟨n, rfl⟩, hx⟩ := ((Set.infinite_range_of_injective hinj).sdiff hfin).nonempty
  refine ⟨_, not_not.1 hx, ?_⟩
  change 0 < (σ : ℝ) * g (some ((σ * ((n : ℤ) + 1) : ℤ) : ℝ))
  rw [g_int]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases hσ with rfl | rfl
  · push_cast
    positivity
  · push_cast
    rw [show (-1 : ℝ) * (1 / (-1 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) by field_simp]
    positivity

end OMA.S_mo_488858.Proof

open OMA.S_mo_488858.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_488858.main := by
  refine ⟨Option ℝ, top, ?_, ?_⟩
  · refine @wllpo (Option ℝ) top none ?_ ?_ ?_
    · intro x hx hmem
      exact absurd (Set.mem_singleton_iff.1 hmem).symm hx
    · intro s hs hns
      exact hs hns
    · intro hc
      have h1 : (Set.univ : Set ℝ).Countable := by
        have := hc.preimage_of_injOn (f := (some : ℝ → Option ℝ)) (Option.some_injective ℝ).injOn
        simpa using this
      exact Cardinal.not_countable_real h1
  · refine @not_llpo (Option ℝ) top none g g_cont ?_ ?_
    · have h := g_closure (-1) (Or.inr rfl)
      have e : {x : Option ℝ | 0 < ((-1 : ℤ) : ℝ) * g x} = {x | g x < 0} := by
        ext x
        simp
      rwa [e] at h
    · have h := g_closure 1 (Or.inl rfl)
      have e : {x : Option ℝ | 0 < ((1 : ℤ) : ℝ) * g x} = {x | 0 < g x} := by
        ext x
        simp
      rwa [e] at h

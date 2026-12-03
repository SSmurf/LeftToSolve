import OMAStatements.S_mo_268378
import Mathlib

namespace OMA.Aux268378

open OMA.S_mo_268378 Topology

universe u v w

lemma sierpinski_test : IsTestPoint Prop True := by
  refine ⟨⟨False, by simp, fun t => Classical.propComplete t⟩, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨g, hg⟩ := @h Prop ⊥ id
    have hc : @Continuous Prop Prop sierpinskiSpace ⊥ (fun t => g t) :=
      @ContinuousMap.continuous Prop Prop sierpinskiSpace ⊥ g
    have hfun : (fun t => g t) = id := funext hg
    rw [hfun] at hc
    have ho : IsOpen (id ⁻¹' ({False} : Set Prop)) :=
      (@continuous_def Prop Prop sierpinskiSpace ⊥ id).1 hc {False}
        (@isOpen_discrete Prop ⊥ (@DiscreteTopology.mk Prop ⊥ rfl) {False})
    rw [Set.preimage_id] at ho
    have hmem : ({False} : Set Prop) ∈ nhds False := ho.mem_nhds rfl
    rw [nhds_false] at hmem
    have h2 : True ∈ ({False} : Set Prop) := by
      rw [Filter.mem_top.1 hmem]
      trivial
    simp at h2
  · intro h
    obtain ⟨g, hg⟩ := @h Prop ⊤ id
    have hc : @Continuous Prop Prop ⊤ sierpinskiSpace (fun t => g t) :=
      @ContinuousMap.continuous Prop Prop ⊤ sierpinskiSpace g
    have hfun : (fun t => g t) = id := funext hg
    rw [hfun] at hc
    have ho : IsOpen[⊤] (id ⁻¹' ({True} : Set Prop)) :=
      (@continuous_def Prop Prop ⊤ sierpinskiSpace id).1 hc {True} isOpen_singleton_true
    rw [Set.preimage_id, TopologicalSpace.isOpen_top_iff] at ho
    rcases ho with ho | ho
    · have h2 : True ∈ ({True} : Set Prop) := rfl
      rw [ho] at h2
      exact h2
    · have h2 : False ∈ ({True} : Set Prop) := by
        rw [ho]
        trivial
      simp at h2
  · refine ⟨⟨fun x => ∃ n, x n, ?_⟩, fun x => ?_⟩
    · rw [continuous_Prop]
      have h2 : {x : ℕ → Prop | ∃ n, x n} = ⋃ n, (fun x : ℕ → Prop => x n) ⁻¹' {True} := by
        ext x
        simp
      rw [h2]
      exact isOpen_iUnion fun n => (continuous_apply n).isOpen_preimage _ isOpen_singleton_true
    · simp

lemma facts {T : Type w} [TopologicalSpace T] {p : T} (h : IsTestPoint T p) :
    ∃ q : T, p ≠ q ∧ (∀ t, t = p ∨ t = q) ∧ IsOpen ({p} : Set T) ∧ ¬ IsOpen ({q} : Set T) := by
  obtain ⟨⟨q, hpq, hT⟩, hnd, hni, F, hF⟩ := h
  have sets : ∀ V : Set T, V = ∅ ∨ V = {p} ∨ V = {q} ∨ V = Set.univ := by
    intro V
    by_cases hp : p ∈ V <;> by_cases hq : q ∈ V
    · right; right; right
      ext t
      rcases hT t with h | h <;> simp [h, hp, hq]
    · right; left
      ext t
      rcases hT t with h | h
      · simp [h, hp]
      · simp [h, hq, hpq.symm]
    · right; right; left
      ext t
      rcases hT t with h | h
      · simp [h, hp, hpq]
      · simp [h, hq]
    · left
      ext t
      rcases hT t with h | h <;> simp [h, hp, hq]
  have hqn : ¬ (IsOpen ({q} : Set T) ∧ IsOpen ({p} : Set T)) := by
    intro hcon
    apply hnd
    intro B _ f
    refine ⟨⟨f, ?_⟩, fun t => rfl⟩
    rw [continuous_def]
    intro s _
    rcases sets (f ⁻¹' s) with h | h | h | h <;> rw [h]
    exacts [isOpen_empty, hcon.2, hcon.1, isOpen_univ]
  have hne : IsOpen ({q} : Set T) ∨ IsOpen ({p} : Set T) := by
    by_contra hcon
    rw [not_or] at hcon
    apply hni
    intro B _ f
    refine ⟨⟨f, ?_⟩, fun b => rfl⟩
    rw [continuous_def]
    intro s hs
    rcases sets s with h | h | h | h
    · rw [h]
      simp
    · rw [h] at hs
      exact absurd hs hcon.2
    · rw [h] at hs
      exact absurd hs hcon.1
    · rw [h]
      simp
  have hp_open : IsOpen ({p} : Set T) := by
    by_contra hpo
    have hqo : IsOpen ({q} : Set T) := hne.resolve_right hpo
    have ho : IsOpen (F ⁻¹' {q}) := F.continuous.isOpen_preimage _ hqo
    rw [isOpen_pi_iff] at ho
    have hmem : (fun _ : ℕ => q) ∈ F ⁻¹' {q} := by
      rcases hT (F fun _ => q) with h | h
      · obtain ⟨n, hn⟩ := (hF _).1 h
        exact absurd hn.symm hpq
      · exact h
    obtain ⟨I, u, hu, hsub⟩ := ho _ hmem
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset I
    have hx : Function.update (fun _ : ℕ => q) n p ∈ (I : Set ℕ).pi u := by
      intro j hj
      have hjn : j ≠ n := fun h => hn (h ▸ hj)
      rw [Function.update_of_ne hjn]
      exact (hu j hj).2
    have h1 : F (Function.update (fun _ : ℕ => q) n p) = q := hsub hx
    have h2 : F (Function.update (fun _ : ℕ => q) n p) = p := (hF _).2 ⟨n, by simp⟩
    exact hpq (h2.symm.trans h1)
  exact ⟨q, hpq, hT, hp_open, fun hqo => hqn ⟨hqo, hp_open⟩⟩

lemma cont_of {T : Type w} [TopologicalSpace T] {p q : T} {X : Type v} [TopologicalSpace X]
    (hpq : p ≠ q) (hT : ∀ t, t = p ∨ t = q)
    (hq : ¬ IsOpen ({q} : Set T)) (f : X → T)
    (hf : IsOpen (f ⁻¹' {p})) : Continuous f := by
  rw [continuous_def]
  intro s hs
  by_cases hqs : q ∈ s
  · by_cases hps : p ∈ s
    · have h2 : s = Set.univ := by
        ext t
        rcases hT t with h | h <;> simp [h, hps, hqs]
      rw [h2]
      exact isOpen_univ
    · exfalso
      apply hq
      have h2 : s = {q} := by
        ext t
        rcases hT t with h | h
        · simp [h, hps, hpq]
        · simp [h, hqs]
      rw [← h2]
      exact hs
  · by_cases hps : p ∈ s
    · have h2 : s = {p} := by
        ext t
        rcases hT t with h | h
        · simp [h, hps]
        · simp [h, hqs, hpq.symm]
      rw [h2]
      exact hf
    · have h2 : s = ∅ := by
        ext t
        rcases hT t with h | h <;> simp [h, hps, hqs]
      rw [h2]
      simp

lemma partB (T : Type w) [TopologicalSpace T] (p : T) (h : IsTestPoint T p)
    (U : Type u) (X : Type v) [TopologicalSpace U] [TopologicalSpace X] (i : C(U, X)) :
    Topology.IsOpenEmbedding i ↔
      ∃! χ : C(X, T), ∃ e : U ≃ₜ {x : X // χ x = p}, ∀ u, (e u).val = i u := by
  obtain ⟨q, hpq, hT, hp, hq⟩ := facts h
  classical
  constructor
  · intro hi
    have hpre : ∀ x : X, (if x ∈ Set.range i then p else q) = p ↔ x ∈ Set.range i := by
      intro x
      by_cases hx : x ∈ Set.range i
      · simp [hx]
      · simp [hx, hpq.symm]
    have hχc : Continuous (fun x : X => if x ∈ Set.range i then p else q) := by
      apply cont_of hpq hT hq
      have h2 : (fun x : X => if x ∈ Set.range i then p else q) ⁻¹' {p} = Set.range i := by
        ext x
        exact hpre x
      rw [h2]
      exact hi.isOpen_range
    have hset : Set.range i = {x : X | (if x ∈ Set.range i then p else q) = p} := by
      ext x
      exact (hpre x).symm
    refine ⟨⟨_, hχc⟩, ⟨hi.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hset),
      fun u => rfl⟩, ?_⟩
    rintro χ' ⟨e', he'⟩
    ext x
    have key : χ' x = p ↔ x ∈ Set.range i := by
      constructor
      · intro hx
        exact ⟨e'.symm ⟨x, hx⟩, by rw [← he', Homeomorph.apply_symm_apply]⟩
      · rintro ⟨u, rfl⟩
        rw [← he']
        exact (e' u).2
    change χ' x = if x ∈ Set.range i then p else q
    by_cases hx : x ∈ Set.range i
    · rw [if_pos hx]
      exact key.2 hx
    · rw [if_neg hx]
      rcases hT (χ' x) with h | h
      · exact absurd (key.1 h) hx
      · exact h
  · rintro ⟨χ, ⟨e, he⟩, -⟩
    have ho : IsOpen {x : X | χ x = p} := χ.continuous.isOpen_preimage _ hp
    have h1 : Topology.IsOpenEmbedding (Subtype.val ∘ e : U → X) :=
      ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
    have h2 : (i : U → X) = Subtype.val ∘ e := funext fun u => (he u).symm
    rw [h2]
    exact h1

end OMA.Aux268378

open OMA.Aux268378 in
theorem OMA.solution : type_of% @OMA.S_mo_268378.main :=
  ⟨⟨Prop, inferInstance, True, sierpinski_test⟩, fun T _ p h U X _ _ i => partB T p h U X i⟩

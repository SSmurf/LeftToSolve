import OMAStatements.S_mo_163276
import Mathlib

namespace OMA.Aux163276
open OMA.S_mo_163276
open Classical

noncomputable def Q : Presheaf.{0,0} Bool where
  obj U := {b : Bool // U ≠ Set.univ → b = false}
  res {U V} _ s := ⟨if V = Set.univ then s.val else false, by intro h; rw [if_neg h]⟩
  res_id {U} s := by
    apply Subtype.ext
    show (if U = Set.univ then s.val else false) = s.val
    by_cases h : U = Set.univ
    · rw [if_pos h]
    · rw [if_neg h, s.property h]
  res_comp {U V W} i j s := by
    apply Subtype.ext
    show (if W = Set.univ then (if V = Set.univ then s.val else false) else false)
      = (if W = Set.univ then s.val else false)
    by_cases h : W = Set.univ
    · have hV : V = Set.univ := Set.eq_univ_of_univ_subset (h ▸ j)
      simp only [if_pos h, if_pos hV]
    · simp only [if_neg h]

def topAt (p : Bool) : TopologicalSpace Bool where
  IsOpen V := p ∈ V → V = Set.univ
  isOpen_univ := fun _ => rfl
  isOpen_inter := fun s t hs ht h => by rw [hs h.1, ht h.2, Set.inter_self]
  isOpen_sUnion := fun S hS h => by
    obtain ⟨V, hVS, hV⟩ := h
    have h1 := hS V hVS hV
    rw [Set.eq_univ_iff_forall]
    intro x
    exact ⟨V, hVS, by rw [h1]; trivial⟩

def val {U : Set Bool} (s : Q.obj U) : Bool := Subtype.val s

def mk (U : Set Bool) (b : Bool) (h : U ≠ Set.univ → b = false) : Q.obj U := ⟨b, h⟩

lemma val_mk (U : Set Bool) (b : Bool) (h : U ≠ Set.univ → b = false) : val (mk U b h) = b := rfl

lemma val_res {U V : Set Bool} (i : V ⊆ U) (s : Q.obj U) :
    val (Q.res i s) = if V = Set.univ then val s else false := rfl

lemma val_inj {U : Set Bool} {a b : Q.obj U} (h : val a = val b) : a = b := Subtype.ext h

lemma val_prop {U : Set Bool} (s : Q.obj U) (h : U ≠ Set.univ) : val s = false := s.property h

lemma sheaf_topAt (p : Bool) : SheafOn Q (topAt p) := by
  intro C hC s hs
  by_cases hu : Set.univ ∈ C
  · have hUn : ⋃₀ C = Set.univ := Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem hu)
    refine ⟨mk _ (val (s ⟨Set.univ, hu⟩)) (fun h => absurd hUn h), ?_, ?_⟩
    · rintro ⟨V, hV⟩
      apply val_inj
      rw [val_res, val_mk]
      by_cases hVu : V = Set.univ
      · subst hVu
        simp
      · simp only [if_neg hVu]
        exact (val_prop (s ⟨V, hV⟩) hVu).symm
    · intro b hb
      have h1 := hb ⟨Set.univ, hu⟩
      apply val_inj
      have h2 := congrArg val h1
      rw [val_res, if_pos rfl] at h2
      rw [val_mk]
      exact h2
  · have hUn : ⋃₀ C ≠ Set.univ := by
      intro h
      have hp : p ∈ ⋃₀ C := by rw [h]; trivial
      obtain ⟨V, hVC, hpV⟩ := hp
      exact hu ((hC V hVC hpV) ▸ hVC)
    refine ⟨mk _ false (fun _ => rfl), ?_, ?_⟩
    · rintro ⟨V, hV⟩
      apply val_inj
      rw [val_res, val_mk]
      have hVu : V ≠ Set.univ := fun h => hu (h ▸ hV)
      rw [if_neg hVu]
      exact (val_prop (s ⟨V, hV⟩) hVu).symm
    · intro b _
      apply val_inj
      rw [val_mk]
      exact val_prop b hUn

lemma not_sep : ¬ SeparatedOn Q (topAt false ⊓ topAt true) := by
  intro h
  obtain ⟨C, hCdef⟩ : ∃ C : Set (Set Bool), C = {{true}, {false}} := ⟨_, rfl⟩
  have hne : ∀ V ∈ C, V ≠ Set.univ := by
    intro V hV hVu
    rw [hCdef] at hV
    rcases hV with rfl | rfl
    · have h1 : false ∈ ({true} : Set Bool) := by rw [hVu]; trivial
      simp at h1
    · have h1 : true ∈ ({false} : Set Bool) := by rw [hVu]; trivial
      simp at h1
  have hopen : ∀ V ∈ C, (topAt false ⊓ topAt true).IsOpen V := by
    intro V hV
    rw [hCdef] at hV
    rcases hV with rfl | rfl
    · have h1 : (topAt false).IsOpen {true} := fun h => by simp at h
      exact IsOpen.mono (t₂ := topAt false) h1 inf_le_left
    · have h1 : (topAt true).IsOpen {false} := fun h => by simp at h
      exact IsOpen.mono (t₂ := topAt true) h1 inf_le_right
  have hUn : ⋃₀ C = Set.univ := by
    rw [Set.eq_univ_iff_forall, hCdef]
    intro x
    cases x
    · exact ⟨{false}, Or.inr rfl, rfl⟩
    · exact ⟨{true}, Or.inl rfl, rfl⟩
  have hs : Matching Q C (fun V => mk V.val false (fun _ => rfl)) := by
    intro V W
    apply val_inj
    rw [val_res, val_res, val_mk, val_mk]
  have key := h C hopen (fun V => mk V.val false (fun _ => rfl)) hs
    (mk _ true (fun h => absurd hUn h)) (mk _ false (fun _ => rfl)) (by
      rintro ⟨V, hV⟩
      apply val_inj
      rw [val_res, if_neg (hne V hV), val_mk]) (by
      rintro ⟨V, hV⟩
      apply val_inj
      rw [val_res, val_mk, val_mk]
      simp)
  have h3 := congrArg val key
  rw [val_mk, val_mk] at h3
  simp at h3

end OMA.Aux163276

open OMA.S_mo_163276 OMA.Aux163276 in
theorem OMA.solution : type_of% @OMA.S_mo_163276.main := by
  refine ⟨fun X Q t r => ⟨fun ht _ C hC => ht C (fun V hV => (isOpen_sup.mp (hC V hV)).1),
    fun ht _ C hC => ht C (fun V hV => (isOpen_sup.mp (hC V hV)).1)⟩, ?_, ?_⟩
  · intro h
    have hsh := h Bool Q (topAt false) (topAt true) (sheaf_topAt false) (sheaf_topAt true)
    apply not_sep
    intro C hC s hs a b ha hb
    exact (hsh C hC s hs).unique ha hb
  · intro h
    apply not_sep
    refine h Bool Q (topAt false) (topAt true) ?_ ?_
    · intro C hC s hs a b ha hb
      exact (sheaf_topAt false C hC s hs).unique ha hb
    · intro C hC s hs a b ha hb
      exact (sheaf_topAt true C hC s hs).unique ha hb

import OMAStatements.S_mo_330176
import Mathlib

namespace OMA.S_mo_330176.Proof

open TopologicalSpace

/-- A Noetherian ring has no infinite strictly descending chain of primes. -/
lemma part1 (R : Type) [CommRing R] [IsNoetherianRing R] : ¬ InfChain (PrimeSpectrum R) := by
  rintro ⟨f, hf⟩
  obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := (· < ·))
    (fun k => (f k).asIdeal.height)
  apply hn
  have hle : f (n + 1) ≤ f n := (PrimeSpectrum.le_iff_specializes _ _).2 (hf n).1
  have hlt : (f (n + 1)).asIdeal < (f n).asIdeal :=
    lt_of_le_of_ne hle fun h => (hf n).2 (PrimeSpectrum.ext h)
  exact Ideal.height_strict_mono_of_isPrime_of_isPrime hlt

/-- The basic open sets: the point `none` and the points `some n` with `k ≤ n`. -/
def U (k : ℕ) : Set (Option ℕ) := {x | ∀ n, x = some n → k ≤ n}

lemma none_mem_U (k : ℕ) : none ∈ U k := fun n h => by simp at h

lemma some_mem_U {k n : ℕ} : some n ∈ U k ↔ k ≤ n := by
  constructor
  · intro h
    exact h n rfl
  · intro h m hm
    rw [← Option.some.inj hm]
    exact h

/-- The topology whose nonempty open sets are the `U k`. -/
abbrev top : TopologicalSpace (Option ℕ) where
  IsOpen s := s = ∅ ∨ ∃ k, s = U k
  isOpen_univ := Or.inr ⟨0, by
    ext x
    simp [U]⟩
  isOpen_inter := by
    rintro s t (rfl | ⟨k, rfl⟩) (rfl | ⟨l, rfl⟩)
    · left; simp
    · left; simp
    · left; simp
    · right
      refine ⟨max k l, ?_⟩
      ext x
      cases x with
      | none => simp [none_mem_U]
      | some n => simp [some_mem_U]
  isOpen_sUnion := by
    classical
    intro S hS
    by_cases hK : ∃ k, U k ∈ S
    · right
      refine ⟨Nat.find hK, ?_⟩
      apply Set.Subset.antisymm
      · apply Set.sUnion_subset
        intro t ht
        rcases hS t ht with rfl | ⟨k, rfl⟩
        · exact Set.empty_subset _
        · intro x hx
          cases x with
          | none => exact none_mem_U _
          | some n => exact some_mem_U.2 ((Nat.find_min' hK ht).trans (some_mem_U.1 hx))
      · exact Set.subset_sUnion_of_mem (Nat.find_spec hK)
    · left
      apply Set.eq_empty_of_subset_empty
      apply Set.sUnion_subset
      intro t ht
      rcases hS t ht with rfl | ⟨k, rfl⟩
      · exact Set.empty_subset _
      · exact absurd ⟨k, ht⟩ hK

section space

variable [TopologicalSpace (Option ℕ)]
  (hopen : ∀ s : Set (Option ℕ), IsOpen s ↔ s = ∅ ∨ ∃ k, s = U k)

include hopen

lemma isOpen_U (k : ℕ) : IsOpen (U k) := (hopen _).2 (Or.inr ⟨k, rfl⟩)

lemma all_compact (s : Set (Option ℕ)) : IsCompact s := by
  classical
  apply isCompact_of_finite_subcover
  intro ι V hV hs
  by_cases hfin : ∃ n, some n ∈ s
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hs (Nat.find_spec hfin))
    refine ⟨{i}, ?_⟩
    rcases (hopen _).1 (hV i) with h | ⟨k, hk⟩
    · rw [h] at hi
      exact absurd hi (Set.notMem_empty _)
    · rw [hk] at hi
      intro y hy
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, hk]
      cases y with
      | none => exact none_mem_U k
      | some n => exact some_mem_U.2 ((some_mem_U.1 hi).trans (Nat.find_min' hfin hy))
  · by_cases hn : none ∈ s
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hs hn)
      refine ⟨{i}, ?_⟩
      intro y hy
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
      cases y with
      | none => exact hi
      | some n => exact absurd ⟨n, hy⟩ hfin
    · refine ⟨∅, ?_⟩
      intro y hy
      cases y with
      | none => exact absurd hy hn
      | some n => exact absurd ⟨n, hy⟩ hfin

lemma noeth : NoetherianSpace (Option ℕ) :=
  noetherianSpace_iff_isCompact.2 (all_compact hopen)

lemma t0 : T0Space (Option ℕ) := by
  rw [t0Space_iff_exists_isOpen_xor_mem]
  have key : ∀ m n : ℕ, m < n → ∃ W : Set (Option ℕ), IsOpen W ∧ Xor (some m ∈ W) (some n ∈ W) :=
    fun m n h => ⟨U (m + 1), isOpen_U hopen _, Or.inr ⟨some_mem_U.2 h, fun h' => by
      have := some_mem_U.1 h'
      omega⟩⟩
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => exact absurd rfl hxy
    | some n => exact ⟨U (n + 1), isOpen_U hopen _, Or.inl ⟨none_mem_U _, fun h' => by
        have := some_mem_U.1 h'
        omega⟩⟩
  | some m =>
    cases y with
    | none => exact ⟨U (m + 1), isOpen_U hopen _, Or.inr ⟨none_mem_U _, fun h' => by
        have := some_mem_U.1 h'
        omega⟩⟩
    | some n =>
      rcases lt_trichotomy m n with h | h | h
      · exact key m n h
      · exact absurd (by rw [h]) hxy
      · obtain ⟨W, hW, hx⟩ := key n m h
        exact ⟨W, hW, hx.symm⟩

lemma sober : QuasiSober (Option ℕ) := by
  refine ⟨fun {S} hS hc => ?_⟩
  rcases (hopen _).1 hc.isOpen_compl with h | ⟨k, hk⟩
  · refine ⟨none, ?_⟩
    rw [isGenericPoint_def, Set.compl_empty_iff.1 h]
    apply Set.eq_univ_of_forall
    intro y
    rw [mem_closure_iff]
    intro W hW hy
    rcases (hopen _).1 hW with h' | ⟨j, hj⟩
    · rw [h'] at hy
      exact absurd hy (Set.notMem_empty _)
    · exact ⟨none, by rw [hj]; exact none_mem_U j, rfl⟩
  · have hS' : S = (U k)ᶜ := by rw [← hk, compl_compl]
    obtain ⟨x, hx⟩ := hS.nonempty
    have hk0 : 0 < k := by
      by_contra h0
      rw [hS'] at hx
      apply hx
      cases x with
      | none => exact none_mem_U _
      | some n => exact some_mem_U.2 (by omega)
    refine ⟨some (k - 1), ?_⟩
    rw [isGenericPoint_def]
    apply Set.Subset.antisymm
    · refine closure_minimal ?_ hc
      rw [Set.singleton_subset_iff, hS']
      intro h'
      have := some_mem_U.1 h'
      omega
    · intro y hy
      rw [hS'] at hy
      rw [mem_closure_iff]
      intro W hW hyW
      rcases (hopen _).1 hW with h' | ⟨j, hj⟩
      · rw [h'] at hyW
        exact absurd hyW (Set.notMem_empty _)
      · refine ⟨some (k - 1), ?_, rfl⟩
        rw [hj] at hyW ⊢
        cases y with
        | none => exact absurd (none_mem_U k) hy
        | some n =>
          have h1 := some_mem_U.1 hyW
          have h2 : ¬ k ≤ n := fun h => hy (some_mem_U.2 h)
          exact some_mem_U.2 (by omega)

lemma spectral : SpectralSpace (Option ℕ) := by
  have h1 := noeth hopen
  have h2 := t0 hopen
  have h3 := sober hopen
  have h4 : QuasiSeparatedSpace (Option ℕ) := ⟨fun _ _ _ _ _ _ => all_compact hopen _⟩
  exact {}

lemma chain : InfChain (Option ℕ) := by
  refine ⟨fun k => some k, fun k => ⟨?_, by simp⟩⟩
  rw [specializes_iff_mem_closure, mem_closure_iff]
  intro W hW hk
  rcases (hopen _).1 hW with h' | ⟨j, hj⟩
  · rw [h'] at hk
    exact absurd hk (Set.notMem_empty _)
  · refine ⟨some (k + 1), ?_, rfl⟩
    rw [hj] at hk ⊢
    have := some_mem_U.1 hk
    exact some_mem_U.2 (by omega)

lemma not_spec (R : Type) [CommRing R] [IsNoetherianRing R] :
    IsEmpty (PrimeSpectrum R ≃ₜ Option ℕ) := by
  refine ⟨fun e => part1 R ?_⟩
  obtain ⟨f, hf⟩ := chain hopen
  exact ⟨fun k => e.symm (f k), fun k => ⟨(hf k).1.map e.symm.continuous,
    fun h => (hf k).2 (e.symm.injective h)⟩⟩

end space

end OMA.S_mo_330176.Proof

open OMA.S_mo_330176.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_330176.main := by
  refine ⟨fun R _ _ => part1 R, Option ℕ, top, ?_, ?_, ?_, ?_⟩
  · exact @spectral top (fun _ => Iff.rfl)
  · exact @noeth top (fun _ => Iff.rfl)
  · exact @chain top (fun _ => Iff.rfl)
  · intro R _ _
    exact @not_spec top (fun _ => Iff.rfl) R _ _

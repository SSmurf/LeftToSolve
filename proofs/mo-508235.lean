import OMAStatements.S_mo_508235
import Mathlib

namespace OMA.S_mo_508235.Proof

open OMA.S_mo_508235

lemma inj (f h : ℤ ≃ ℤ) (H : ∀ m k : ℤ, k ≠ m → r f m k = r h m k) : f = h := by
  have hs : f.symm = h.symm := by
    ext k
    have := H (k+1) k (by omega)
    unfold r at this
    linarith
  have := congrArg Equiv.symm hs
  simpa using this

end OMA.S_mo_508235.Proof

open OMA.S_mo_508235 OMA.S_mo_508235.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_508235.main := by
  refine ⟨?_, inj, ?_, ?_⟩
  · intro f m k hkm
    refine ⟨?_, ?_, ?_⟩
    · have hne : m ≠ f.symm m - r f m k := by
        unfold r
        intro h
        have : f.symm m = f.symm k := by linarith
        exact hkm (f.symm.injective this).symm
      have : agrees f (g m k) (r f m k) = {m, f.symm m - r f m k} := by
        ext x
        simp only [agrees, g, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hx
          by_cases hxm : x = m
          · exact Or.inl hxm
          · right
            rw [if_neg hxm] at hx
            have := congrArg f.symm hx
            simp at this
            linarith
        · intro hx
          rcases hx with hx | hx
          · rw [if_pos hx, hx]; unfold r; simp
          · rw [if_neg (by rw [hx]; exact Ne.symm hne), hx]; simp
      unfold c
      rw [this, Set.ncard_pair hne]
    · intro n hn
      have hsub : agrees f (g m k) n ⊆ {f.symm m - n} := by
        intro x hx
        simp only [agrees, g, Set.mem_ofPred_eq] at hx
        by_cases hxm : x = m
        · exfalso
          rw [if_pos hxm] at hx
          have := congrArg f.symm hx
          simp at this
          apply hn
          unfold r
          rw [← this, hxm]; ring
        · rw [if_neg hxm] at hx
          have := congrArg f.symm hx
          simp at this
          rw [Set.mem_singleton_iff]; linarith
      unfold c
      calc _ ≤ ({f.symm m - n} : Set ℤ).ncard :=
            Set.ncard_le_ncard hsub (Set.finite_singleton _)
        _ = 1 := Set.ncard_singleton _
    · unfold r
      rw [sub_eq_zero, Equiv.symm_apply_eq]
  · obtain ⟨e, he⟩ := exists_surjective_nat (ℤ × ℤ)
    refine ⟨e, fun p _ => he p, fun f h H => inj f h (fun m k hkm => ?_)⟩
    obtain ⟨n, hn⟩ := he (m, k)
    have := H n (by rw [hn]; exact hkm)
    rwa [hn] at this
  · intro f
    refine ⟨0, ?_⟩
    have : agrees f f 0 = Set.univ := by ext x; simp [agrees]
    rw [this]; exact Set.infinite_univ

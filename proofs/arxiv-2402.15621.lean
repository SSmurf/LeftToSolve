import OMAStatements.S_arxiv_2402_15621

open OMA.S_arxiv_2402_15621

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15621.main := by
  intro E V K _ _ _ k c x e u w hne hf v
  have aux : ∀ (bu bw bv : Bool) (P : Prop) [Decidable P], bu ≠ bw →
      ((if bu = bv ∧ P then (0:K) else 1) - (if bw = bv ∧ P then 0 else 1)) =
        (if bu = bv then -1 else 1) * (if P then 1 else 0) := by
    intro bu bw bv P _ h
    by_cases hP : P <;> cases bu <;> cases bw <;> cases bv <;> simp_all
  have key : ∀ z : Fin k → V, cutDistance (K := K) c u v z - cutDistance (K := K) c w v z =
      (if c e u = c e v then -1 else 1) * (if ∀ i, c e (z i) = c e v then 1 else 0) := by
    intro z
    unfold cutDistance
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
    · exact aux _ _ _ _ hne
    · intro f _ hfe
      rw [hf f hfe, sub_self]
    · intro h; exact absurd (Finset.mem_univ e) h
  unfold contracted
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, key, mul_assoc, ← Finset.mul_sum, boole_mul]
  rw [Fintype.sum_pow]
  congr 1
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Fintype.prod_ite_zero]
  split_ifs <;> rfl

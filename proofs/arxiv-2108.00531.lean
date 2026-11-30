import OMAStatements.S_arxiv_2108_00531

namespace P210800531

theorem fill {n : ℕ} (a : Fin n →₀ ℕ) : ∀ m : ℕ, m ≤ ∑ k, a k →
    ∃ c : Fin n →₀ ℕ, c ≤ a ∧ ∑ k, c k = m := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨0, Finsupp.le_def.2 fun _ => Nat.zero_le _, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨c, hca, hcs⟩ := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, c k < a k := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      have : ∑ k, a k ≤ ∑ k, c k := Finset.sum_le_sum fun k _ => hcon k
      omega
    refine ⟨c + Finsupp.single k 1, ?_, ?_⟩
    · rw [Finsupp.le_def]
      intro j
      rw [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h
        omega
      · have := (Finsupp.le_def.1 hca) j
        omega
    · simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply, hcs]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

end P210800531

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_00531.main := by
  intro n K _ I _
  constructor
  · intro hpoly u v hu hv hdeg hnle i hi
    obtain ⟨j0, hj0⟩ : ∃ j, v j < u j := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      exact hnle (Finsupp.le_def.2 hcon)
    set a : Fin n →₀ ℕ := (v - u) - Finsupp.single i 1 with ha
    have hacoord : ∀ k, a k + (if i = k then 1 else 0) = v k - u k := by
      intro k
      rw [ha, Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h
        omega
      · omega
    have hsum1 : ∑ k, a k + 1 = ∑ k, (v k - u k) := by
      have := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hacoord k)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)] at this
      exact this
    have hsum2 : ∑ k, v k + ∑ k, (u k - v k) = ∑ k, u k + ∑ k, (v k - u k) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by omega
    have hsum3 : 1 ≤ ∑ k, (u k - v k) :=
      le_trans (by omega : 1 ≤ u j0 - v j0)
        (Finset.single_le_sum (f := fun k => u k - v k) (fun k _ => Nat.zero_le _)
          (Finset.mem_univ j0))
    obtain ⟨c, hca, hcs⟩ := P210800531.fill a (∑ k, v k - ∑ k, u k) (by omega)
    have hca' := Finsupp.le_def.1 hca
    have hw_sum : ∑ k, (u + c) k = ∑ k, v k := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, hcs]
      omega
    have hw_mem : monomial (u + c) (1 : K) ∈ I := by
      have : monomial (u + c) (1 : K) = monomial c 1 * monomial u 1 := by
        rw [monomial_mul, one_mul, add_comm]
      rw [this]
      exact I.mul_mem_left _ hu
    have hwi : (u + c) i < v i := by
      have h1 := hca' i
      have h2 := hacoord i
      rw [if_pos rfl] at h2
      rw [Finsupp.add_apply]
      omega
    obtain ⟨j, hj, hjm⟩ := hpoly (∑ k, v k) v (u + c) rfl hw_sum hv hw_mem i hwi
    refine ⟨j, ?_, hjm⟩
    have h1 := hca' j
    have h2 := hacoord j
    rw [Finsupp.add_apply] at hj
    split_ifs at h2 with hij
    · subst hij
      omega
    · omega
  · intro hP d u v hu hv hum hvm i hi
    have hnle : ¬ v ≤ u := by
      intro hle
      have hle' := Finsupp.le_def.1 hle
      have : ∑ k, v k < ∑ k, u k :=
        Finset.sum_lt_sum (fun k _ => hle' k) ⟨i, Finset.mem_univ _, hi⟩
      omega
    exact hP v u hvm hum (by omega) hnle i hi

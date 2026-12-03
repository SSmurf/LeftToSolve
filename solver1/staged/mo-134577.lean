import OMAStatements.S_mo_134577

namespace P134577

open OMA.S_mo_134577

theorem bounded : ∀ n ≤ 8, ∀ k ≤ 8,
    ((partitions n).filter fun a => evenParts a = k).card =
        ((partitions n).filter fun a => largestRepeated a = k).card ∧
      ((partitions n).filter fun a => evenParts a = k).card =
        ((partitions n).filter fun a => halfMult a = k).card := by
  decide +kernel

theorem small : ∀ n ≤ 8, ∀ a ∈ partitions n,
    evenParts a ≤ 8 ∧ largestRepeated a ≤ 8 ∧ halfMult a ≤ 8 := by
  decide +kernel

end P134577

open OMA.S_mo_134577 P134577 in
/-- For `n ≤ 8` the three statistics are compared value by value by a finite computation;
every statistic is at most `8`, so larger values have no partitions at all. -/
theorem OMA.solution : type_of% @OMA.S_mo_134577.main := by
  intro n hn k
  by_cases hk : k ≤ 8
  · exact bounded n hn k hk
  · have e1 : ((partitions n).filter fun a => evenParts a = k) = ∅ :=
      Finset.filter_false_of_mem fun a ha => by have := (small n hn a ha).1; omega
    have e2 : ((partitions n).filter fun a => largestRepeated a = k) = ∅ :=
      Finset.filter_false_of_mem fun a ha => by have := (small n hn a ha).2.1; omega
    have e3 : ((partitions n).filter fun a => halfMult a = k) = ∅ :=
      Finset.filter_false_of_mem fun a ha => by have := (small n hn a ha).2.2; omega
    rw [e1, e2, e3]
    exact ⟨rfl, rfl⟩

import OMAStatements.S_mo_265118
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265118.main := by
  intro n C i
  have z2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  constructor
  · rintro ⟨T, ⟨c0, hc0⟩, hT⟩
    have hi : ∏ c ∈ T, c.val i = 1 := by have := congrFun hT i; simpa using this
    have hall : ∀ c ∈ T, c.val i = 1 := by
      intro c hc
      rcases z2 (c.val i) with h | h
      · exfalso
        rw [Finset.prod_eq_zero hc h] at hi
        exact zero_ne_one hi
      · exact h
    refine ⟨⟨c0, hall c0 hc0⟩, fun j hj => ?_⟩
    have hjp : ∏ c ∈ T, c.val j = 0 := by
      have := congrFun hT j
      rw [Pi.single_eq_of_ne hj] at this
      exact this
    obtain ⟨c, hc, hcj⟩ := Finset.prod_eq_zero_iff.1 hjp
    exact ⟨c, by rw [hall c hc, hcj]; exact one_ne_zero⟩
  · rintro ⟨⟨c0, hc0⟩, hsep⟩
    have hd : ∀ j : Fin n, ∃ d : C, d.val i = 1 ∧ (j ≠ i → d.val j = 0) := by
      intro j
      by_cases hj : j = i
      · exact ⟨c0, hc0, fun h => absurd hj h⟩
      · obtain ⟨c, hc⟩ := hsep j hj
        rcases z2 (c.val i) with h | h
        · have hcj : c.val j = 1 := by
            rcases z2 (c.val j) with h' | h'
            · exact absurd (h.trans h'.symm) hc
            · exact h'
          rcases z2 (c0.val j) with h0 | h0
          · exact ⟨c0, hc0, fun _ => h0⟩
          · refine ⟨c0 + c, ?_, fun _ => ?_⟩
            · show c0.val i + c.val i = 1
              rw [hc0, h]; decide
            · show c0.val j + c.val j = 0
              rw [h0, hcj]; decide
        · have hcj : c.val j = 0 := by
            rcases z2 (c.val j) with h' | h'
            · exact h'
            · exact absurd (h.trans h'.symm) hc
          exact ⟨c, h, fun _ => hcj⟩
    choose d hd1 hd2 using hd
    classical
    refine ⟨insert c0 (Finset.univ.image d), Finset.insert_nonempty _ _, ?_⟩
    funext j
    by_cases hj : j = i
    · rw [hj, Pi.single_eq_same]
      apply Finset.prod_eq_one
      intro c hc
      rcases Finset.mem_insert.1 hc with hc | hc
      · rw [hc]; exact hc0
      · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hc
        rw [← hk]; exact hd1 k
    · rw [Pi.single_eq_of_ne hj]
      exact Finset.prod_eq_zero
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_univ j))) (hd2 j hj)

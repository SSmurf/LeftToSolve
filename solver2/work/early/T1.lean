import Mathlib
open Finset
example (n : ℕ) : ((((Icc 1 (n + 6) ×ˢ Icc 1 (n + 6) ×ˢ Icc 1 (n + 6)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n + 6 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1).filter
          fun t : ℕ × ℕ × ℕ => ¬ 3 ≤ t.2.2).filter fun t : ℕ × ℕ × ℕ => t.2.2 = 1).card =
      (Icc 1 ((n + 5) / 2)).card := by
    apply Finset.card_nbij' (fun t => t.2.1) (fun y => (n + 5 - y, y, 1))
    · rintro ⟨x, y, z⟩ h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq] at h ⊢
      trace_state
      omega
    all_goals sorry

import OMAStatements.S_arxiv_2609_19540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19540.main := by
  intro A _ ρ payoff C hC hρ hsum hpay n
  induction n with
  | zero => intro path; simpa [OMA.S_arxiv_2609_19540.pathTotal] using hpay path
  | succ n ih =>
    intro path
    simp only [OMA.S_arxiv_2609_19540.pathTotal]
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hρ path i) (ih _).1
    · calc ∑ i : A, ρ path i * OMA.S_arxiv_2609_19540.pathTotal ρ payoff n (path ++ [i])
          ≤ ∑ i : A, ρ path i * C :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _).2 (hρ path i)
        _ = (∑ i : A, ρ path i) * C := by rw [Finset.sum_mul]
        _ ≤ 1 * C := mul_le_mul_of_nonneg_right (hsum path) hC
        _ = C := one_mul C

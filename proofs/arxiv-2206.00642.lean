import OMAStatements.S_arxiv_2206_00642

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00642.main := by
  intro J hJ k
  choose P hP using hJ
  induction k with
  | zero =>
    intro n
    refine ⟨Polynomial.C (if n = 0 then 1 else 0), fun m _ => ?_⟩
    split_ifs <;> simp [PowerSeries.coeff_one, *]
  | succ k ih =>
    choose Q hQ using ih
    intro n
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q p.1 * P p.2, fun m hm => ?_⟩
    rw [pow_succ, PowerSeries.coeff_mul, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.eval_mul, hQ p.1 m hm, hP p.2 m hm]

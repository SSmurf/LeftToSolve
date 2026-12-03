import OMAStatements.S_mo_458204
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_458204.main := by
  intro n hn x hx
  set M := univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x with hM
  set S := ∑ i, x i with hS
  set Q := ∑ i, x i ^ 2 with hQ
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hle : ∀ i, x i ≤ M := fun i => Finset.le_sup' x (mem_univ i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hn⟩, mem_univ _⟩ : (univ : Finset (Fin n)).Nonempty) x
  rw [← hM] at hk
  have hSle : S ≤ n * M := by
    have : S ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => hle i
    simpa using this
  have hMS : M ≤ S := by
    rw [hk]
    exact Finset.single_le_sum (f := x) (fun i _ => (hx i).le) (mem_univ k)
  -- sums without k
  have hS' : S = x k + ∑ i ∈ univ.erase k, x i := (Finset.add_sum_erase _ _ (mem_univ k)).symm
  have hQ' : Q = x k ^ 2 + ∑ i ∈ univ.erase k, x i ^ 2 :=
    (Finset.add_sum_erase _ (fun i => x i ^ 2) (mem_univ k)).symm
  have hcs : (∑ i ∈ univ.erase k, x i) ^ 2 ≤ ((n:ℝ) - 1) * ∑ i ∈ univ.erase k, x i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := univ.erase k) (f := x)
    have hc : ((univ.erase k).card : ℝ) = (n:ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Fintype.card_fin]
      push_cast [Nat.cast_sub hn]
      ring
    rwa [hc] at h
  have h3 : ((n:ℝ) * M - S) ^ 2 ≤ ((n:ℝ) - 1) * (n * Q - S ^ 2) := by
    rw [hS', hQ', ← hk]
    nlinarith [hcs]
  -- deviations from the maximum
  have hd : ∑ i, (M - x i) ^ 2 ≤ ((n:ℝ) * M - S) ^ 2 := by
    have hD : ∑ i, (M - x i) = (n:ℝ) * M - S := by
      simp [Finset.sum_sub_distrib, hS]
    have h1 : ∀ i, (M - x i) ^ 2 ≤ (M - x i) * ((n:ℝ) * M - S) := by
      intro i
      have h0 : 0 ≤ M - x i := sub_nonneg.2 (hle i)
      have h2 : M - x i ≤ (n:ℝ) * M - S := by
        rw [← hD]
        exact Finset.single_le_sum (f := fun i => M - x i)
          (fun j _ => sub_nonneg.2 (hle j)) (mem_univ i)
      nlinarith
    calc ∑ i, (M - x i) ^ 2 ≤ ∑ i, (M - x i) * ((n:ℝ) * M - S) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ((n:ℝ) * M - S) ^ 2 := by rw [← Finset.sum_mul, hD]; ring
  have hd2 : ∑ i, (M - x i) ^ 2 = (n:ℝ) * M ^ 2 - 2 * M * S + Q := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS, hQ]
    simp
  have hnpos : (0:ℝ) < n := by linarith
  refine ⟨?_, hMS, ?_, ?_⟩
  · rw [div_le_iff₀ hnpos]; linarith
  · rw [le_div_iff₀ hnpos]
    have := Real.abs_le_sqrt h3
    have h5 := le_abs_self ((n:ℝ) * M - S)
    linarith
  · rw [div_le_iff₀ hnpos]
    have h6 : √((n * Q - S ^ 2) / ((n : ℝ) - 1)) ≤ (n:ℝ) * M - S := by
      rw [Real.sqrt_le_left (by linarith)]
      rcases eq_or_lt_of_le hn1 with h1 | h1
      · rw [← h1]; simp; positivity
      · rw [div_le_iff₀ (by linarith)]
        rw [hd2] at hd
        nlinarith
    linarith

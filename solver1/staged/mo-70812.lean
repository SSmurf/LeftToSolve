import OMAStatements.S_mo_70812

namespace P70812

open scoped ENNReal

lemma inner1 (g : ℕ → ℝ≥0∞) (s μ : ℕ) :
    (∑' l : ℕ, if s = 2 * μ + l then g l else 0) = if 2 * μ ≤ s then g (s - 2 * μ) else 0 := by
  split_ifs with h
  · have e : ∀ l, (if s = 2 * μ + l then g l else 0) = if l = s - 2 * μ then g l else 0 := by
      intro l
      by_cases hl : l = s - 2 * μ
      · rw [if_pos (by omega), if_pos hl]
      · rw [if_neg (by omega), if_neg hl]
    simp_rw [e]
    exact tsum_ite_eq (s - 2 * μ) g
  · have e : ∀ l, (if s = 2 * μ + l then g l else 0) = 0 := by
      intro l
      rw [if_neg (by omega)]
    simp_rw [e]
    exact tsum_zero

lemma inner2 (g : ℕ → ℝ≥0∞) (s n : ℕ) :
    (∑' m : ℕ, if n + m = s then g m else 0) = if n ≤ s then g (s - n) else 0 := by
  split_ifs with h
  · have e : ∀ m, (if n + m = s then g m else 0) = if m = s - n then g m else 0 := by
      intro m
      by_cases hm : m = s - n
      · rw [if_pos (by omega), if_pos hm]
      · rw [if_neg (by omega), if_neg hm]
    simp_rw [e]
    exact tsum_ite_eq (s - n) g
  · have e : ∀ m, (if n + m = s then g m else 0) = 0 := by
      intro m
      rw [if_neg (by omega)]
    simp_rw [e]
    exact tsum_zero

end P70812

open P70812 in
theorem OMA.solution : type_of% @OMA.S_mo_70812.main := by
  intro f
  let F : ℕ → ℕ → ℕ → ℕ → ENNReal := fun n m μ l =>
    if n + m = 2 * μ + l then f n m μ l else 0
  have hL : ∀ n m, ∑ μ ∈ Finset.range ((m + n) / 2 + 1), f n m μ (n + m - 2 * μ) =
      ∑' μ, ∑' l, F n m μ l := by
    intro n m
    have e1 : ∀ μ, (∑' l, F n m μ l) =
        if 2 * μ ≤ n + m then f n m μ (n + m - 2 * μ) else 0 :=
      fun μ => inner1 (f n m μ) (n + m) μ
    rw [tsum_congr e1]
    rw [tsum_eq_sum (s := Finset.range ((m + n) / 2 + 1))]
    · apply Finset.sum_congr rfl
      intro μ hμ
      rw [Finset.mem_range] at hμ
      rw [if_pos (by omega)]
    · intro μ hμ
      rw [Finset.mem_range] at hμ
      rw [if_neg (by omega)]
  have hR : ∀ l μ, ∑ n ∈ Finset.range (2 * μ + l + 1), f n (2 * μ + l - n) μ l =
      ∑' n, ∑' m, F n m μ l := by
    intro l μ
    have e1 : ∀ n, (∑' m, F n m μ l) =
        if n ≤ 2 * μ + l then f n (2 * μ + l - n) μ l else 0 :=
      fun n => inner2 (fun m => f n m μ l) (2 * μ + l) n
    rw [tsum_congr e1]
    rw [tsum_eq_sum (s := Finset.range (2 * μ + l + 1))]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_range] at hn
      rw [if_pos (by omega)]
    · intro n hn
      rw [Finset.mem_range] at hn
      rw [if_neg (by omega)]
  rw [tsum_congr fun n => tsum_congr fun m => hL n m]
  rw [tsum_congr fun l => tsum_congr fun μ => hR l μ]
  calc ∑' n, ∑' m, ∑' μ, ∑' l, F n m μ l = ∑' n, ∑' m, ∑' l, ∑' μ, F n m μ l :=
        tsum_congr fun n => tsum_congr fun m => ENNReal.tsum_comm
    _ = ∑' n, ∑' l, ∑' m, ∑' μ, F n m μ l := tsum_congr fun n => ENNReal.tsum_comm
    _ = ∑' l, ∑' n, ∑' m, ∑' μ, F n m μ l := ENNReal.tsum_comm
    _ = ∑' l, ∑' n, ∑' μ, ∑' m, F n m μ l :=
        tsum_congr fun l => tsum_congr fun n => ENNReal.tsum_comm
    _ = ∑' l, ∑' μ, ∑' n, ∑' m, F n m μ l := tsum_congr fun l => ENNReal.tsum_comm

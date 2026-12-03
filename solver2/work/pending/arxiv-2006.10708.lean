import OMAStatements.S_arxiv_2006_10708
import Mathlib

namespace OMA.Aux200610708
open OMA.S_arxiv_2006_10708

lemma f_val (t x : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    f (t - x) = (if x ≤ t then 1 else 0) - 1 / 2 - t + x := by
  unfold f
  by_cases h : x ≤ t
  · rw [if_pos h, Int.fract_eq_self.mpr ⟨by linarith, by linarith [hx.1]⟩]; ring
  · rw [if_neg h]
    have : Int.fract (t - x) = t - x + 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith [hx.2], by linarith, -1, by push_cast; ring⟩
    rw [this]; ring

lemma sum_pairs (x : ℕ → ℝ) : ∀ m : ℕ, (∀ k < m, x (2 * k + 1) = 1 - x (2 * k)) →
    ∑ k ∈ Finset.range (2 * m), x k = m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih (fun k hk => h k (by omega)),
      h m (by omega)]
    push_cast; ring

end OMA.Aux200610708

open OMA.S_arxiv_2006_10708 OMA.Aux200610708 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10708.main := by
  intro m x hx hpair t ht0 ht1
  have h1 : ∀ k ∈ Finset.range (2 * m),
      f (t - x k) = (if x k ≤ t then (1 : ℝ) else 0) - 1 / 2 - t + x k :=
    fun k hk => f_val t (x k) ht0 ht1 (hx k (Finset.mem_range.mp hk))
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_pairs x m hpair, Finset.card_filter]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

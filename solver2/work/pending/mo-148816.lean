import OMAStatements.S_mo_148816
import Mathlib

namespace OMA.Aux148816
open OMA.S_mo_148816

theorem conv_abs {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    ∑ x, |conv f g x| ≤ (∑ x, |f x|) * (∑ x, |g x|) := by
  calc ∑ x, |conv f g x| ≤ ∑ x, ∑ y, |f y| * |g (x - y)| := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        unfold conv
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl (fun y _ => abs_mul _ _)))
    _ = ∑ y, ∑ x, |f y| * |g (x - y)| := Finset.sum_comm
    _ = ∑ y, |f y| * ∑ x, |g x| := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => rfl)
    _ = (∑ x, |f x|) * (∑ x, |g x|) := by rw [Finset.sum_mul]

theorem conv_sum {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    ∑ x, conv f g x = (∑ x, f x) * (∑ x, g x) := by
  calc ∑ x, conv f g x = ∑ x, ∑ y, f y * g (x - y) := rfl
    _ = ∑ y, ∑ x, f y * g (x - y) := Finset.sum_comm
    _ = ∑ y, f y * ∑ x, g x := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => rfl)
    _ = (∑ x, f x) * (∑ x, g x) := by rw [Finset.sum_mul]

theorem law_sum {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1) :
    ∀ n, ∑ x, lawSum μ n x = 1 := by
  intro n
  induction n with
  | zero => simp [lawSum]
  | succ n ih =>
    show ∑ x, conv (lawSum μ n) μ x = 1
    rw [conv_sum, ih, hμ, one_mul]

theorem step {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1) (n : ℕ) (x : ZMod p) :
    lawSum μ (n + 1) x - 1 / (p : ℝ) =
      conv (fun y => lawSum μ n y - 1 / (p : ℝ)) (fun y => μ y - 1 / (p : ℝ)) x := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have e1 := law_sum μ hμ n
  have e2 : ∑ y, μ (x - y) = 1 := by
    rw [← hμ]
    exact Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun y => rfl)
  have e3 : ∀ y, (lawSum μ n y - 1 / (p : ℝ)) * (μ (x - y) - 1 / (p : ℝ)) =
      lawSum μ n y * μ (x - y) - 1 / (p : ℝ) * lawSum μ n y - 1 / (p : ℝ) * μ (x - y)
        + 1 / (p : ℝ) * (1 / (p : ℝ)) := fun y => by ring
  show conv (lawSum μ n) μ x - 1 / (p : ℝ) = _
  unfold conv
  simp only [e3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  ring

theorem key {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1) :
    ∀ n, ∑ x, |lawSum μ (n + 1) x - 1 / (p : ℝ)| ≤ (∑ x, |μ x - 1 / (p : ℝ)|) ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    have h1 : ∀ x, lawSum μ 1 x = μ x := by
      intro x
      show conv (Pi.single 0 1) μ x = μ x
      simp [conv, Pi.single_apply]
    simp [h1]
  | succ n ih =>
    have h0 : (0 : ℝ) ≤ ∑ x, |μ x - 1 / (p : ℝ)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    calc ∑ x, |lawSum μ (n + 1 + 1) x - 1 / (p : ℝ)|
        = ∑ x, |conv (fun y => lawSum μ (n + 1) y - 1 / (p : ℝ))
            (fun y => μ y - 1 / (p : ℝ)) x| := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [step μ hμ (n + 1) x]
      _ ≤ (∑ x, |lawSum μ (n + 1) x - 1 / (p : ℝ)|) * (∑ x, |μ x - 1 / (p : ℝ)|) :=
          conv_abs _ _
      _ ≤ (∑ x, |μ x - 1 / (p : ℝ)|) ^ (n + 1) * (∑ x, |μ x - 1 / (p : ℝ)|) :=
          mul_le_mul_of_nonneg_right ih h0
      _ = (∑ x, |μ x - 1 / (p : ℝ)|) ^ (n + 1 + 1) := (pow_succ _ _).symm

theorem sum2 (f : ZMod 2 → ℝ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

noncomputable def mu (δ : ℝ) : ZMod 2 → ℝ := fun x => if x = 0 then 1 / 2 + δ else 1 / 2 - δ

theorem mu0 (δ : ℝ) : mu δ 0 = 1 / 2 + δ := by simp [mu]
theorem mu1 (δ : ℝ) : mu δ 1 = 1 / 2 - δ := by
  have : (1 : ZMod 2) ≠ 0 := by decide
  simp [mu, this]

theorem law2 (δ : ℝ) : ∀ n, lawSum (mu δ) n 0 = 1 / 2 + (2 * δ) ^ n / 2 ∧
    lawSum (mu δ) n 1 = 1 / 2 - (2 * δ) ^ n / 2 := by
  intro n
  induction n with
  | zero =>
    have : (1 : ZMod 2) ≠ 0 := by decide
    constructor
    · simp [lawSum] <;> norm_num
    · simp [lawSum, this] <;> norm_num
  | succ n ih =>
    have a1 : (0 : ZMod 2) - 0 = 0 := by decide
    have a2 : (0 : ZMod 2) - 1 = 1 := by decide
    have a3 : (1 : ZMod 2) - 0 = 1 := by decide
    have a4 : (1 : ZMod 2) - 1 = 0 := by decide
    constructor
    · show conv (lawSum (mu δ) n) (mu δ) 0 = _
      unfold conv
      rw [sum2, a1, a2, ih.1, ih.2, mu0, mu1]
      ring
    · show conv (lawSum (mu δ) n) (mu δ) 1 = _
      unfold conv
      rw [sum2, a3, a4, ih.1, ih.2, mu0, mu1]
      ring

end OMA.Aux148816

open OMA.S_mo_148816 OMA.Aux148816 in
theorem OMA.solution : type_of% @OMA.S_mo_148816.main := by
  refine ⟨?_, ?_⟩
  · intro p _ μ _ hμ n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := key μ hμ m
    unfold tv unif
    rw [show 2 * ((∑ x, |μ x - 1 / (p : ℝ)|) / 2) = ∑ x, |μ x - 1 / (p : ℝ)| by ring]
    linarith
  · intro δ h0 h1
    refine ⟨mu δ, ?_, ?_, ?_, ?_⟩
    · intro x
      unfold mu
      split_ifs <;> linarith
    · rw [sum2, mu0, mu1]; ring
    · unfold tv unif
      rw [sum2, mu0, mu1]
      rw [show (1 / 2 + δ - 1 / ((2 : ℕ) : ℝ)) = δ by push_cast; ring,
        show (1 / 2 - δ - 1 / ((2 : ℕ) : ℝ)) = -δ by push_cast; ring, abs_neg, abs_of_nonneg h0]
      ring
    · intro n
      obtain ⟨e0, e1⟩ := law2 δ n
      have hpow : (0 : ℝ) ≤ (2 * δ) ^ n / 2 := by positivity
      unfold tv unif
      rw [sum2, e0, e1]
      rw [show (1 / 2 + (2 * δ) ^ n / 2 - 1 / ((2 : ℕ) : ℝ)) = (2 * δ) ^ n / 2 by push_cast; ring,
        show (1 / 2 - (2 * δ) ^ n / 2 - 1 / ((2 : ℕ) : ℝ)) = -((2 * δ) ^ n / 2) by
          push_cast; ring, abs_neg, abs_of_nonneg hpow]
      ring

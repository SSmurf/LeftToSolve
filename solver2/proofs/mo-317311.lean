import OMAStatements.S_mo_317311
import Mathlib

namespace OMA.Aux317311
open OMA.S_mo_317311

theorem sum_ind_le {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] (c : ℝ) (hc : 0 ≤ c)
    (huniq : ∀ a b, P a → P b → a = b) : ∑ l, (if P l then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter P).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact huniq a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  have h2 : ((Finset.univ.filter P).card : ℝ) ≤ 1 := by exact_mod_cast h1
  nlinarith

theorem H_nonneg (p N : ℕ) (k l : Fin p × Fin N) : 0 ≤ Hhat p N k l := by
  unfold Hhat
  have hk : ((k.2 : ℕ) : ℝ) < N := by exact_mod_cast k.2.2
  have h0 : (0 : ℝ) ≤ ((k.2 : ℕ) : ℝ) := Nat.cast_nonneg _
  apply div_nonneg _ (by linarith)
  apply add_nonneg <;> split_ifs <;> linarith

theorem S1_le (p N : ℕ) (k : Fin p × Fin N) :
    ∑ l : Fin p × Fin N,
      (if (l.1 : ℕ) = (k.1 : ℕ) + 1 ∧ (l.2 : ℕ) = 0 then ((k.2 : ℕ) : ℝ) + 1 else 0)
      ≤ ((k.2 : ℕ) : ℝ) + 1 :=
  sum_ind_le _ _ (by positivity)
    (fun a b ha hb => Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem S2_le (p N : ℕ) (k : Fin p × Fin N) :
    ∑ l : Fin p × Fin N,
      (if (l.1 : ℕ) + 1 = (k.1 : ℕ) ∧ (l.2 : ℕ) + 1 = N then (N : ℝ) - ((k.2 : ℕ) : ℝ) else 0)
      ≤ (N : ℝ) - ((k.2 : ℕ) : ℝ) :=
  sum_ind_le _ _ (by have : ((k.2 : ℕ) : ℝ) < N := by exact_mod_cast k.2.2
                     linarith)
    (fun a b ha hb => Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem S1_zero (p N : ℕ) (k : Fin p × Fin N) (h : (k.1 : ℕ) + 1 = p) :
    ∑ l : Fin p × Fin N,
      (if (l.1 : ℕ) = (k.1 : ℕ) + 1 ∧ (l.2 : ℕ) = 0 then ((k.2 : ℕ) : ℝ) + 1 else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro l _
  rw [if_neg]
  intro hl
  have := l.1.2
  omega

theorem row_eq (p N : ℕ) (k : Fin p × Fin N) :
    ∑ l, Hhat p N k l =
      ((∑ l : Fin p × Fin N,
        (if (l.1 : ℕ) = (k.1 : ℕ) + 1 ∧ (l.2 : ℕ) = 0 then ((k.2 : ℕ) : ℝ) + 1 else 0)) +
      (∑ l : Fin p × Fin N,
        (if (l.1 : ℕ) + 1 = (k.1 : ℕ) ∧ (l.2 : ℕ) + 1 = N then (N : ℝ) - ((k.2 : ℕ) : ℝ) else 0)))
        / ((N : ℝ) + 1) := by
  simp only [Hhat]
  rw [← Finset.sum_div, Finset.sum_add_distrib]

theorem row_le (p N : ℕ) (k : Fin p × Fin N) : ∑ l, Hhat p N k l ≤ 1 := by
  rw [row_eq, div_le_one (by positivity)]
  linarith [S1_le p N k, S2_le p N k]

theorem row_bd (p N : ℕ) (k : Fin p × Fin N) (h : (k.1 : ℕ) + 1 = p) :
    ∑ l, Hhat p N k l ≤ ((N : ℝ) - ((k.2 : ℕ) : ℝ)) / ((N : ℝ) + 1) := by
  rw [row_eq, S1_zero p N k h, zero_add]
  exact div_le_div_of_nonneg_right (S2_le p N k) (by positivity)

theorem H_l0 (p N : ℕ) (k l : Fin p × Fin N) (h1 : (l.1 : ℕ) = (k.1 : ℕ) + 1)
    (h2 : (l.2 : ℕ) = 0) : (((k.2 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) ≤ Hhat p N k l := by
  unfold Hhat
  rw [if_pos ⟨h1, h2⟩]
  have hk : ((k.2 : ℕ) : ℝ) < N := by exact_mod_cast k.2.2
  apply div_le_div_of_nonneg_right _ (by positivity)
  split_ifs <;> linarith

theorem real_key (p N : ℕ) (hN : 1 ≤ N) (g : Fin p × Fin N → ℝ) (hg : ∀ k, 0 ≤ g k)
    (hstar : ∀ k, g k ≤ ∑ l, Hhat p N k l * g l) : ∀ k, g k = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨k0, hk0⟩ := hcon
  obtain ⟨km, -, hmax⟩ := Finset.exists_max_image Finset.univ g ⟨k0, Finset.mem_univ _⟩
  have hM : 0 < g km :=
    lt_of_lt_of_le (lt_of_le_of_ne (hg k0) (Ne.symm hk0)) (hmax k0 (Finset.mem_univ _))
  have hle : ∀ l, g l ≤ g km := fun l => hmax l (Finset.mem_univ _)
  have claim : ∀ d : ℕ, ∀ k : Fin p × Fin N, (k.1 : ℕ) + d + 1 = p → g k < g km := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have h1 : ∑ l, Hhat p N k l * g l ≤ ∑ l, Hhat p N k l * g km :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hle l) (H_nonneg p N k l)
      rw [← Finset.sum_mul] at h1
      have h2 := row_bd p N k (by omega)
      have hk2 : (0 : ℝ) ≤ ((k.2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h3 : ((N : ℝ) - ((k.2 : ℕ) : ℝ)) / ((N : ℝ) + 1) < 1 := by
        rw [div_lt_one hNpos]; linarith
      have h4 : (∑ l, Hhat p N k l) * g km < g km := by nlinarith
      linarith [hstar k]
    | succ d ih =>
      intro k hk
      have hi : (k.1 : ℕ) + 1 < p := by omega
      let l0 : Fin p × Fin N := (⟨(k.1 : ℕ) + 1, hi⟩, ⟨0, by omega⟩)
      have hl0 : g l0 < g km := ih l0 (by show (k.1 : ℕ) + 1 + d + 1 = p; omega)
      have e : ∑ l, Hhat p N k l * g l
          = (∑ l, Hhat p N k l) * g km - ∑ l, Hhat p N k l * (g km - g l) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      have h5 : Hhat p N k l0 * (g km - g l0) ≤ ∑ l, Hhat p N k l * (g km - g l) :=
        Finset.single_le_sum (f := fun l => Hhat p N k l * (g km - g l))
          (fun l _ => mul_nonneg (H_nonneg p N k l) (by linarith [hle l])) (Finset.mem_univ l0)
      have h6 := H_l0 p N k l0 rfl rfl
      have hk2 : (0 : ℝ) ≤ ((k.2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h7 : 0 < Hhat p N k l0 := lt_of_lt_of_le (by positivity) h6
      have h8 : 0 < Hhat p N k l0 * (g km - g l0) := mul_pos h7 (by linarith)
      have h9 := row_le p N k
      have h10 : (∑ l, Hhat p N k l) * g km ≤ g km := by nlinarith
      linarith [hstar k]
  have := claim (p - 1 - km.1) km (by have := km.1.2; omega)
  exact lt_irrefl _ this

end OMA.Aux317311

open OMA.Aux317311 OMA.S_mo_317311 in
theorem OMA.solution : type_of% @OMA.S_mo_317311.main := by
  intro p N hN μ v hv heig
  by_contra hμ
  push_neg at hμ
  apply hv
  have hz := real_key p N hN (fun k => ‖v k‖) (fun k => norm_nonneg _) ?_
  · ext k; exact norm_eq_zero.1 (hz k)
  · intro k
    have h1 : ‖μ‖ * ‖v k‖ = ‖∑ l, (Hhat p N k l : ℂ) * v l‖ := by rw [heig k, norm_mul]
    have h2 : ‖∑ l, (Hhat p N k l : ℂ) * v l‖ ≤ ∑ l, Hhat p N k l * ‖v l‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (H_nonneg p N k l)]
    have h3 : ‖v k‖ ≤ ‖μ‖ * ‖v k‖ := le_mul_of_one_le_left (norm_nonneg _) hμ
    show ‖v k‖ ≤ ∑ l, Hhat p N k l * ‖v l‖
    linarith

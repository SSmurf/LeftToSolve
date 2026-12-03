import OMAStatements.S_mo_402997
import Mathlib

namespace OMA.Aux402997

open OMA.S_mo_402997

theorem indLC {d : ℕ} (P : (Fin d → ℤ) → Prop) [DecidablePred P]
    (hP : ∀ (x y z : Fin d → ℤ) (t : ℝ), P x → P y → 0 ≤ t → t ≤ 1 →
      (∀ i, (z i : ℝ) = t * x i + (1 - t) * y i) → P z) :
    IsLogConcave (fun w => if P w then (1 : ℝ) else 0) := by
  refine ⟨fun x => by show (0 : ℝ) ≤ (if P x then (1 : ℝ) else 0); split_ifs <;> norm_num, ?_⟩
  intro x y z t ht0 ht1 hz
  show (if P x then (1 : ℝ) else 0) ^ t * (if P y then (1 : ℝ) else 0) ^ (1 - t) ≤ (if P z then (1 : ℝ) else 0)
  have hFz : (0 : ℝ) ≤ (if P z then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  by_cases hx : P x
  · by_cases hy : P y
    · have := hP x y z t hx hy ht0 ht1 hz
      simp [hx, hy, this]
    · simp only [hx, hy, if_true, if_false, Real.one_rpow, one_mul]
      by_cases h1 : 1 - t = 0
      · have hzx : z = x := by
          funext i
          have h2 := hz i
          have ht : t = 1 := by linarith
          rw [ht] at h2
          have h3 : (z i : ℝ) = x i := by linarith
          exact_mod_cast h3
        rw [h1, Real.rpow_zero, hzx, if_pos hx]
      · rw [Real.zero_rpow h1]; exact hFz
  · simp only [hx, if_false]
    by_cases h0 : t = 0
    · have hzy : z = y := by
        funext i
        have h2 := hz i
        rw [h0] at h2
        have h3 : (z i : ℝ) = y i := by linarith
        exact_mod_cast h3
      rw [h0, Real.rpow_zero, one_mul, sub_zero, Real.rpow_one, hzy]
    · rw [Real.zero_rpow h0, zero_mul]; exact hFz

theorem segP (a : Fin 2 → ℤ) (ha : a 0 = 1) (x y z : Fin 2 → ℤ) (t : ℝ)
    (hx : x = 0 ∨ x = a) (hy : y = 0 ∨ y = a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : ∀ i, (z i : ℝ) = t * x i + (1 - t) * y i) : z = 0 ∨ z = a := by
  have key : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (∀ i, (z i : ℝ) = r * a i) → z = 0 ∨ z = a := by
    intro r hr0 hr1 hzr
    have h0 := hzr 0
    rw [ha] at h0
    have h1 : (0 : ℝ) ≤ (z 0 : ℝ) := by rw [h0]; simpa using hr0
    have h2 : (z 0 : ℝ) ≤ 1 := by rw [h0]; simpa using hr1
    have h1' : (0 : ℤ) ≤ z 0 := by exact_mod_cast h1
    have h2' : z 0 ≤ 1 := by exact_mod_cast h2
    have h3 : z 0 = 0 ∨ z 0 = 1 := by omega
    rcases h3 with h3 | h3
    · left
      have hr : r = 0 := by rw [h3] at h0; simpa using h0.symm
      funext i
      have := hzr i
      rw [hr, zero_mul] at this
      exact_mod_cast this
    · right
      have hr : r = 1 := by rw [h3] at h0; simpa using h0.symm
      funext i
      have := hzr i
      rw [hr, one_mul] at this
      exact_mod_cast this
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    funext i
    have := hz i
    rw [hx, hy] at this
    simp at this
    exact this
  · refine key (1 - t) (by linarith) (by linarith) fun i => ?_
    have := hz i
    rw [hx, hy] at this
    simpa using this
  · refine key t ht0 ht1 fun i => ?_
    have := hz i
    rw [hx, hy] at this
    simpa using this
  · right
    funext i
    have := hz i
    rw [hx, hy] at this
    have h3 : (z i : ℝ) = a i := by linarith
    exact_mod_cast h3

def pa : Fin 2 → ℤ := ![1, 1]
def pb : Fin 2 → ℤ := ![1, -1]

noncomputable def F (a : Fin 2 → ℤ) : (Fin 2 → ℤ) → ℝ :=
  fun w => if w = 0 ∨ w = a then (1 : ℝ) else 0

theorem lcF (a : Fin 2 → ℤ) (ha : a 0 = 1) : IsLogConcave (F a) :=
  indLC (fun w => w = 0 ∨ w = a) fun x y z t hx hy ht0 ht1 hz =>
    segP a ha x y z t hx hy ht0 ht1 hz

theorem finF (a : Fin 2 → ℤ) : (Function.support (F a)).Finite := by
  refine Set.Finite.subset ((Set.finite_singleton a).insert 0) ?_
  intro w hw
  by_contra hc
  apply hw
  have : ¬ (w = 0 ∨ w = a) := by
    intro h
    apply hc
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h
  simp [F, this]

theorem convval (z : Fin 2 → ℤ) :
    conv (F pa) (F pb) z = F pb z + F pb (z - pa) := by
  unfold conv
  have hne : (0 : Fin 2 → ℤ) ≠ pa := by
    intro h
    have := congrFun h 0
    simp [pa] at this
  rw [tsum_eq_sum (s := {0, pa})]
  · rw [Finset.sum_pair hne]
    simp [F]
  · intro w hw
    have : ¬ (w = 0 ∨ w = pa) := by
      intro h
      apply hw
      rcases h with h | h <;> simp [h]
    simp [F, this]

end OMA.Aux402997

open OMA.S_mo_402997 OMA.Aux402997 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402997.main) := by
  intro h
  have h1 := h 2 (F pa) (F pb) (finF pa) (finF pb) (lcF pa (by simp [pa])) (lcF pb (by simp [pb]))
  have h2 := h1.2 ![0, 0] ![2, 0] ![1, 0] (1 / 2) (by norm_num) (by norm_num) (by
    intro i
    fin_cases i <;> norm_num)
  rw [convval, convval, convval] at h2
  have e1 : F pb ![0, 0] + F pb (![0, 0] - pa) = 1 := by
    have a1 : (![0, 0] : Fin 2 → ℤ) = 0 := by decide
    have a2 : ¬ ((![0, 0] : Fin 2 → ℤ) - pa = 0 ∨ (![0, 0] : Fin 2 → ℤ) - pa = pb) := by decide
    simp only [F, a2, if_false]
    simp [a1]
  have e2 : F pb ![2, 0] + F pb (![2, 0] - pa) = 1 := by
    have a1 : ¬ ((![2, 0] : Fin 2 → ℤ) = 0 ∨ (![2, 0] : Fin 2 → ℤ) = pb) := by decide
    have a2 : (![2, 0] : Fin 2 → ℤ) - pa = pb := by decide
    simp only [F, a1, if_false]
    simp [a2]
  have e3 : F pb ![1, 0] + F pb (![1, 0] - pa) = 0 := by
    have a1 : ¬ ((![1, 0] : Fin 2 → ℤ) = 0 ∨ (![1, 0] : Fin 2 → ℤ) = pb) := by decide
    have a2 : ¬ ((![1, 0] : Fin 2 → ℤ) - pa = 0 ∨ (![1, 0] : Fin 2 → ℤ) - pa = pb) := by decide
    simp only [F, a1, a2, if_false]
    simp
  rw [e1, e2, e3] at h2
  norm_num at h2

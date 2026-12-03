import OMAStatements.S_mo_275542
import Mathlib

namespace OMA.Aux275542

open OMA.S_mo_275542

def U1 (q : ℤ × ℤ) : Prop := 2 * |q.2| < 3 * |q.1|
def X2 (q : ℤ × ℤ) : Prop := 6 * |q.1| < |q.2|

def M (P : ℤ × ℤ → Prop) (m : ℤ × ℤ) : Prop :=
  ∃ r, P r ∧ ∃ l : ℤ, m = (r.1, r.2 + 9 * l * r.1)

def O : ℕ → ℤ × ℤ → Prop
  | 0 => fun q => q = (1, 0)
  | n + 1 => fun q => ∃ m, M (O n) m ∧ ∃ k : ℤ, q = (m.1 + k * m.2, m.2)

theorem O_mono (n : ℕ) (q : ℤ × ℤ) (h : O n q) : O (n + 1) q :=
  ⟨q, ⟨q, h, 0, by simp⟩, 0, by simp⟩

theorem M_mono (n : ℕ) (m : ℤ × ℤ) (h : M (O n) m) : M (O (n + 1)) m := by
  obtain ⟨r, hr, l, rfl⟩ := h
  exact ⟨r, O_mono n r hr, l, rfl⟩

theorem O_T (n : ℕ) (q : ℤ × ℤ) (h : O n q) (k : ℤ) : O n (q.1 + k * q.2, q.2) := by
  cases n with
  | zero =>
    have hq : q = (1, 0) := h
    subst hq
    show ((1 : ℤ) + k * 0, (0 : ℤ)) = (1, 0)
    simp
  | succ n =>
    obtain ⟨m, hm, k0, rfl⟩ := h
    refine ⟨m, hm, k0 + k, ?_⟩
    show (m.1 + k0 * m.2 + k * m.2, m.2) = (m.1 + (k0 + k) * m.2, m.2)
    rw [add_mul, add_assoc]

theorem M_L (P : ℤ × ℤ → Prop) (m : ℤ × ℤ) (h : M P m) (l : ℤ) :
    M P (m.1, m.2 + 9 * l * m.1) := by
  obtain ⟨r, hr, l0, rfl⟩ := h
  refine ⟨r, hr, l0 + l, ?_⟩
  show (r.1, r.2 + 9 * l0 * r.1 + 9 * l * r.1) = (r.1, r.2 + 9 * (l0 + l) * r.1)
  congr 1
  ring

theorem pp1 (q : ℤ × ℤ) (h : X2 q) (k : ℤ) (hk : k ≠ 0) : U1 (q.1 + k * q.2, q.2) := by
  unfold X2 at h
  show 2 * |q.2| < 3 * |q.1 + k * q.2|
  have h1 : |q.2| ≤ |k * q.2| := by
    rw [abs_mul]
    have := Int.one_le_abs hk
    nlinarith [abs_nonneg q.2]
  have h2 : |k * q.2| ≤ |q.1 + k * q.2| + |q.1| := by
    have := abs_sub (q.1 + k * q.2) q.1
    simpa using this
  linarith [abs_nonneg q.1]

theorem pp2 (q : ℤ × ℤ) (h : U1 q) (l : ℤ) (hl : l ≠ 0) : X2 (q.1, q.2 + 9 * l * q.1) := by
  unfold U1 at h
  show 6 * |q.1| < |q.2 + 9 * l * q.1|
  have h1 : 9 * |q.1| ≤ |9 * l * q.1| := by
    rw [abs_mul, abs_mul]
    have := Int.one_le_abs hl
    have h9 : |(9 : ℤ)| = 9 := by norm_num
    rw [h9]
    nlinarith [abs_nonneg q.1]
  have h2 : |9 * l * q.1| ≤ |q.2 + 9 * l * q.1| + |q.2| := by
    have := abs_sub (q.2 + 9 * l * q.1) q.2
    simpa using this
  linarith [abs_nonneg q.2]

theorem main_ind : ∀ n, (∀ q, O n q → U1 q ∨ (X2 q ∧ ∃ j, j + 1 = n ∧ M (O j) q)) ∧
    (∀ m, M (O n) m → X2 m ∨ (U1 m ∧ O n m)) := by
  intro n
  induction n with
  | zero =>
    have hC : ∀ q, O 0 q → U1 q ∨ (X2 q ∧ ∃ j, j + 1 = 0 ∧ M (O j) q) := by
      intro q hq
      left
      have hq' : q = (1, 0) := hq
      subst hq'
      norm_num [U1]
    refine ⟨hC, ?_⟩
    rintro m ⟨r, hr, l, rfl⟩
    have hr' : r = (1, 0) := hr
    subst hr'
    by_cases hl : l = 0
    · right
      subst hl
      refine ⟨by norm_num [U1], ?_⟩
      show ((1 : ℤ), (0 : ℤ) + 9 * 0 * 1) = (1, 0)
      norm_num
    · left
      exact pp2 (1, 0) (by norm_num [U1]) l hl
  | succ n ih =>
    obtain ⟨hC, hD⟩ := ih
    have hC' : ∀ q, O (n + 1) q → U1 q ∨ (X2 q ∧ ∃ j, j + 1 = n + 1 ∧ M (O j) q) := by
      rintro q ⟨m, hm, k, rfl⟩
      rcases hD m hm with hX | ⟨hU, hO⟩
      · by_cases hk : k = 0
        · right
          subst hk
          simp only [zero_mul, add_zero]
          exact ⟨hX, n, rfl, hm⟩
        · left
          exact pp1 m hX k hk
      · have hO' := O_T n m hO k
        rcases hC _ hO' with h | ⟨hX, j, hj, hM⟩
        · left
          exact h
        · right
          subst hj
          exact ⟨hX, j + 1, rfl, M_mono j _ hM⟩
    refine ⟨hC', ?_⟩
    rintro m ⟨r, hr, l, rfl⟩
    rcases hC' r hr with hU | ⟨hX, j, hj, hM⟩
    · by_cases hl : l = 0
      · right
        subst hl
        simp only [mul_zero, zero_mul, add_zero]
        exact ⟨hU, hr⟩
      · left
        exact pp2 r hU l hl
    · have hjn : j = n := by omega
      subst hjn
      have hM' := M_L (O j) r hM l
      rcases hD _ hM' with h | ⟨hU, hO⟩
      · left
        exact h
      · right
        exact ⟨hU, O_mono j _ hO⟩

def act (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (q : ℤ × ℤ) : ℤ × ℤ :=
  (g 0 0 * q.1 + g 0 1 * q.2, g 1 0 * q.1 + g 1 1 * q.2)

def W (q : ℤ × ℤ) : Prop := ∃ n, O n q

def Inv (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop := ∀ q, W q → W (act g q)

theorem act_mul (g h : Matrix.SpecialLinearGroup (Fin 2) ℤ) (q : ℤ × ℤ) :
    act (g * h) q = act g (act h q) := by
  unfold act
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> simp only <;> ring

theorem W_T (k : ℤ) (q : ℤ × ℤ) (h : W q) : W (q.1 + k * q.2, q.2) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, O_T n q hn k⟩

theorem W_L (l : ℤ) (q : ℤ × ℤ) (h : W q) : W (q.1, q.2 + 9 * l * q.1) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, (q.1, q.2 + 9 * l * q.1), ⟨q, hn, l, rfl⟩, 0, ?_⟩
  simp

theorem inv_T : Inv T ∧ Inv T⁻¹ := by
  constructor
  · intro q hq
    have := W_T 1 q hq
    have e : act T q = (q.1 + 1 * q.2, q.2) := by
      simp [act, T]
    rw [e]
    exact this
  · intro q hq
    have := W_T (-1) q hq
    have hTi : T⁻¹ = (⟨!![1, -1; 0, 1], by simp [Matrix.det_fin_two]⟩ :
        Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
      apply inv_eq_of_mul_eq_one_right
      apply Subtype.ext
      show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, -1; 0, 1] = 1
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      norm_num
    have e : act T⁻¹ q = (q.1 + (-1) * q.2, q.2) := by
      rw [hTi]
      simp [act]
    rw [e]
    exact this

theorem inv_L : Inv (L 9) ∧ Inv (L 9)⁻¹ := by
  constructor
  · intro q hq
    have := W_L 1 q hq
    have e : act (L 9) q = (q.1, q.2 + 9 * 1 * q.1) := by
      simp [act, L]
      ring
    rw [e]
    exact this
  · intro q hq
    have := W_L (-1) q hq
    have hLi : (L 9)⁻¹ = (⟨!![1, 0; -9, 1], by simp [Matrix.det_fin_two]⟩ :
        Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
      apply inv_eq_of_mul_eq_one_right
      apply Subtype.ext
      show (!![1, 0; ((9 : ℕ) : ℤ), 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; -9, 1] = 1
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      norm_num
    have e : act (L 9)⁻¹ q = (q.1, q.2 + 9 * (-1) * q.1) := by
      rw [hLi]
      simp [act]
      ring
    rw [e]
    exact this

theorem closure_inv (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hg : g ∈ Subgroup.closure ({T, L 9} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))) :
    Inv g ∧ Inv g⁻¹ := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact inv_T
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact inv_L
  | one =>
    have h1 : Inv 1 := by
      intro q hq
      have e : act 1 q = q := by
        simp [act]
      rw [e]
      exact hq
    refine ⟨h1, ?_⟩
    rw [inv_one]
    exact h1
  | mul x y _ _ hx hy =>
    refine ⟨?_, ?_⟩
    · intro q hq
      rw [act_mul]
      exact hx.1 _ (hy.1 q hq)
    · intro q hq
      rw [mul_inv_rev, act_mul]
      exact hy.2 _ (hx.2 q hq)
  | inv x _ hx =>
    refine ⟨hx.2, ?_⟩
    rw [inv_inv]
    exact hx.1

def g0 : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![-8, -3; 27, 10], by simp [Matrix.det_fin_two]⟩

end OMA.Aux275542

open OMA.S_mo_275542 OMA.Aux275542 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275542.main) := by
  intro h
  have h9 := h 9 (by norm_num)
  have hg : g0 ∈ CongruenceSubgroup.Gamma1 9 := by
    rw [CongruenceSubgroup.Gamma1_mem]
    refine ⟨?_, ?_, ?_⟩ <;> simp [g0] <;> decide
  rw [← h9] at hg
  have hI := (closure_inv g0 hg).1 (1, 0) ⟨0, rfl⟩
  have e : act g0 (1, 0) = (-8, 27) := by
    simp [act, g0]
  rw [e] at hI
  obtain ⟨n, hn⟩ := hI
  rcases (main_ind n).1 _ hn with h1 | ⟨h2, _⟩
  · norm_num [U1] at h1
  · norm_num [X2] at h2

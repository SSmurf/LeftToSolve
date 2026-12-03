import OMAStatements.S_mo_447167
import Mathlib

namespace OMA.S_mo_447167.Proof
open OMA.S_mo_447167

theorem helper (A B C t : ℝ) (hA : 0 < A) (ht : 0 < t) (ht1 : t ≤ 1)
    (hM : 2 * (|C| + B + 1) * t ≤ A) : -A * t + B * t ^ 2 + C * t ^ 3 < 0 := by
  have hC := le_abs_self C
  have hC0 := abs_nonneg C
  have h1 : C * t ^ 3 ≤ |C| * t ^ 3 := mul_le_mul_of_nonneg_right hC (by positivity)
  have h2 : |C| * t ^ 3 ≤ |C| * t ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hC0
    nlinarith [sq_nonneg t]
  have h3a : (B + |C|) * t ≤ A / 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h3a ht.le
  have h4 := mul_pos hA ht
  nlinarith

theorem L (A B C ε : ℝ) (hε : 0 < ε)
    (h : ∀ t : ℝ, t ≠ 0 → |t| < ε → 0 < A * t + B * t ^ 2 + C * t ^ 3) : A = 0 ∧ 0 < B := by
  have hB : 0 < B := by
    have he : 0 < ε / 2 := by positivity
    have h1 := h (ε / 2) he.ne' (by rw [abs_of_pos he]; linarith)
    have h2 := h (-(ε / 2)) (neg_ne_zero.2 he.ne') (by rw [abs_neg, abs_of_pos he]; linarith)
    have h3 : 0 < B * (ε / 2) ^ 2 := by nlinarith
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg (ε / 2)]
  refine ⟨?_, hB⟩
  by_contra hA
  have hM : 0 < |C| + B + 1 := by positivity
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · obtain ⟨t, htdef⟩ : ∃ t, t = min (ε / 2) (min 1 (-A / (2 * (|C| + B + 1)))) := ⟨_, rfl⟩
    have ht : 0 < t := by
      rw [htdef]
      exact lt_min (by positivity) (lt_min one_pos (div_pos (by linarith) (by positivity)))
    have ht1 : t ≤ 1 := by
      rw [htdef]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have ht2 : t ≤ -A / (2 * (|C| + B + 1)) := by
      rw [htdef]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hte : t < ε := by
      rw [htdef]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hM' : 2 * (|C| + B + 1) * t ≤ -A := by
      rw [le_div_iff₀ (by positivity)] at ht2
      linarith
    have k1 := helper (-A) B C t (by linarith) ht ht1 hM'
    have k2 := h t ht.ne' (by rw [abs_of_pos ht]; exact hte)
    linarith
  · obtain ⟨t, htdef⟩ : ∃ t, t = min (ε / 2) (min 1 (A / (2 * (|C| + B + 1)))) := ⟨_, rfl⟩
    have ht : 0 < t := by
      rw [htdef]
      exact lt_min (by positivity) (lt_min one_pos (div_pos (by linarith) (by positivity)))
    have ht1 : t ≤ 1 := by
      rw [htdef]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have ht2 : t ≤ A / (2 * (|C| + B + 1)) := by
      rw [htdef]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hte : t < ε := by
      rw [htdef]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hM' : 2 * (|-C| + B + 1) * t ≤ A := by
      rw [le_div_iff₀ (by positivity)] at ht2
      rw [abs_neg]
      linarith
    have k1 := helper A B (-C) t hpos ht ht1 hM'
    have k2 := h (-t) (neg_ne_zero.2 ht.ne') (by rw [abs_neg, abs_of_pos ht]; exact hte)
    nlinarith

def cA (c : Fin 10 → ℝ) (x y u v : ℝ) : ℝ :=
  c 1 * u + c 2 * v + 2 * c 3 * x * u + c 4 * (x * v + y * u) + 2 * c 5 * y * v
    + 3 * c 6 * x ^ 2 * u + c 7 * (x ^ 2 * v + 2 * x * y * u)
    + c 8 * (2 * x * y * v + y ^ 2 * u) + 3 * c 9 * y ^ 2 * v

def cB (c : Fin 10 → ℝ) (x y u v : ℝ) : ℝ :=
  c 3 * u ^ 2 + c 4 * u * v + c 5 * v ^ 2 + 3 * c 6 * x * u ^ 2
    + c 7 * (2 * x * u * v + y * u ^ 2) + c 8 * (x * v ^ 2 + 2 * y * u * v)
    + 3 * c 9 * y * v ^ 2

def cC (c : Fin 10 → ℝ) (u v : ℝ) : ℝ :=
  c 6 * u ^ 3 + c 7 * u ^ 2 * v + c 8 * u * v ^ 2 + c 9 * v ^ 3

theorem expand (c : Fin 10 → ℝ) (x y u v t : ℝ) :
    cubic c (x + t * u, y + t * v) = cubic c (x, y) + cA c x y u v * t + cB c x y u v * t ^ 2
      + cC c u v * t ^ 3 := by
  unfold cubic cA cB cC
  ring

theorem near (x y u v t ε : ℝ) (huv : 0 < |u| + |v|) (ht0 : t ≠ 0) (ht : |t| < ε / (|u| + |v|)) :
    ((x + t * u, y + t * v) : ℝ × ℝ) ≠ (x, y) ∧ dist ((x + t * u, y + t * v) : ℝ × ℝ) (x, y) < ε := by
  constructor
  · intro heq
    have h1 : x + t * u = x := congrArg Prod.fst heq
    have h2 : y + t * v = y := congrArg Prod.snd heq
    have hu : u = 0 := by
      have : t * u = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ht0
      · exact h
    have hv : v = 0 := by
      have : t * v = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ht0
      · exact h
    rw [hu, hv] at huv
    simp at huv
  · rw [lt_div_iff₀ huv] at ht
    have h1 : |t * u| ≤ |t| * (|u| + |v|) := by
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg u, abs_nonneg v]
    have h2 : |t * v| ≤ |t| * (|u| + |v|) := by
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg u, abs_nonneg v]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [add_sub_cancel_left]
    exact max_lt (by linarith) (by linarith)

end OMA.S_mo_447167.Proof

open OMA.S_mo_447167 OMA.S_mo_447167.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_447167.main := by
  intro c p q hp hq
  by_contra hne
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  obtain ⟨u, hu⟩ : ∃ u, u = x' - x := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y' - y := ⟨_, rfl⟩
  have hx' : x' = x + 1 * u := by rw [hu]; ring
  have hy' : y' = y + 1 * v := by rw [hv]; ring
  have huv : 0 < |u| + |v| := by
    by_contra hcon
    have h1 := abs_nonneg u
    have h2 := abs_nonneg v
    have hu0 : u = 0 := abs_eq_zero.1 (by linarith)
    have hv0 : v = 0 := abs_eq_zero.1 (by linarith)
    apply hne
    rw [hx', hy', hu0, hv0]
    simp
  obtain ⟨ε₁, hε₁, h1⟩ := hp
  obtain ⟨ε₂, hε₂, h2⟩ := hq
  have L1 := L (cA c x y u v) (cB c x y u v) (cC c u v) (ε₁ / (|u| + |v|)) (div_pos hε₁ huv) (fun t ht0 ht => by
    obtain ⟨n1, n2⟩ := near x y u v t ε₁ huv ht0 ht
    have := h1 _ n1 n2
    rw [expand] at this
    linarith)
  have L2 := L (cA c x y u v + 2 * cB c x y u v + 3 * cC c u v) (cB c x y u v + 3 * cC c u v) (cC c u v) (ε₂ / (|u| + |v|)) (div_pos hε₂ huv) (fun s hs0 hs => by
    obtain ⟨n1, n2⟩ := near x' y' u v s ε₂ huv hs0 hs
    have := h2 _ n1 n2
    have e1 : ((x' + s * u, y' + s * v) : ℝ × ℝ) = (x + (1 + s) * u, y + (1 + s) * v) := by
      rw [hx', hy']
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
    have e2 : ((x', y') : ℝ × ℝ) = (x + 1 * u, y + 1 * v) := by rw [hx', hy']
    rw [e1, e2, expand, expand] at this
    linarith)
  obtain ⟨a1, b1⟩ := L1
  obtain ⟨a2, b2⟩ := L2
  linarith

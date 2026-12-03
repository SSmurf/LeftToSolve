import OMAStatements.S_arxiv_1807_11899
import Mathlib

namespace OMA.Aux180711899
open OMA.S_arxiv_1807_11899 PowerSeries

lemma d_even (j : ℕ) : d (2 * j) = 0 := by
  unfold d
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]; simp

lemma d_odd (j : ℕ) : d (2 * j + 1) = 1 + d j := by
  unfold d
  have : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
  rw [this, padicValNat.mul (by norm_num) (by omega), padicValNat_self]
  push_cast; ring

lemma coeff_sq (a : ℕ → ZMod 2) (n : ℕ) :
    coeff n (mk a * mk a) = if Even n then a (n / 2) else 0 := by
  classical
  rw [coeff_mul]
  simp only [coeff_mk]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal n) (fun p => p.1 = p.2)]
  have h2 : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => ¬ p.1 = p.2), a p.1 * a p.2 = 0 := by
    apply Finset.sum_involution (fun p _ => p.swap)
    case hg₁ =>
      intro p hp
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm (a p.2)]
      exact CharTwo.add_self_eq_zero _
    case hg₃ =>
      intro p hp _ h
      rw [Finset.mem_filter] at hp
      apply hp.2
      have := congrArg Prod.fst h
      simpa using this.symm
    case g_mem =>
      intro p hp
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      refine ⟨?_, fun h => hp.2 h.symm⟩
      simp only [Prod.fst_swap, Prod.snd_swap]
      omega
    case hg₄ =>
      intro p hp; simp
  rw [h2, add_zero]
  split_ifs with he
  · obtain ⟨k, hk⟩ := he
    have h3 : (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 = p.2) = {(k, k)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [h3, Finset.sum_singleton]
    have h4 : n / 2 = k := by omega
    rw [h4]
    generalize a k = t
    revert t
    decide
  · have h3 : (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 = p.2) = ∅ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.notMem_empty, iff_false,
        not_and]
      intro h1 h2
      apply he
      exact ⟨x, by omega⟩
    rw [h3, Finset.sum_empty]

end OMA.Aux180711899

open OMA.S_arxiv_1807_11899 OMA.Aux180711899 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_11899.main := by
  have hE : ∀ n, coeff n (D ^ 2) = if Even n then d (n / 2) else 0 := by
    intro n; rw [pow_two]; exact coeff_sq d n
  have hD : ∀ n, coeff n D = d n := fun n => coeff_mk n d
  have e : (X : PowerSeries (ZMod 2)) * (1 + X ^ 2) * D ^ 2 + (1 + X ^ 2) * D + X
      = X ^ 1 * D ^ 2 + X ^ 3 * D ^ 2 + D + X ^ 2 * D + X := by ring
  rw [e]
  ext n
  simp only [map_add, coeff_X_pow_mul', hE, hD, coeff_X, map_zero]
  have d0 : d 0 = 0 := d_even 0
  have d1 : d 1 = 1 := by have := d_odd 0; simpa [d0] using this
  have d2 : d 2 = 0 := d_even 1
  rcases n with _ | _ | _ | k
  · simp [d0]
  · simp [d0, d1]; decide
  · simp [d0, d2]
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have a1 : 1 ≤ 2 * j + 3 := by omega
      have a2 : 3 ≤ 2 * j + 3 := by omega
      have a3 : 2 ≤ 2 * j + 3 := by omega
      have b1 : Even (2 * j + 3 - 1) := ⟨j + 1, by omega⟩
      have b2 : Even (2 * j + 3 - 3) := ⟨j, by omega⟩
      have c1 : (2 * j + 3 - 1) / 2 = j + 1 := by omega
      have c2 : (2 * j + 3 - 3) / 2 = j := by omega
      have c3 : 2 * j + 3 - 2 = 2 * j + 1 := by omega
      have c4 : 2 * j + 3 = 2 * (j + 1) + 1 := by omega
      have c5 : 2 * j + 3 ≠ 1 := by omega
      rw [if_pos a1, if_pos a2, if_pos a3, if_pos b1, if_pos b2, c1, c2, c3, if_neg c5]
      rw [c4, d_odd, d_odd]
      generalize d (j + 1) = s
      generalize d j = t
      revert s t
      decide
    · have a1 : 1 ≤ 2 * j + 1 + 3 := by omega
      have a2 : 3 ≤ 2 * j + 1 + 3 := by omega
      have a3 : 2 ≤ 2 * j + 1 + 3 := by omega
      have b1 : ¬ Even (2 * j + 1 + 3 - 1) := by
        rw [Nat.not_even_iff_odd]; exact ⟨j + 1, by omega⟩
      have b2 : ¬ Even (2 * j + 1 + 3 - 3) := by
        rw [Nat.not_even_iff_odd]; exact ⟨j, by omega⟩
      have c3 : 2 * j + 1 + 3 - 2 = 2 * (j + 1) := by omega
      have c4 : 2 * j + 1 + 3 = 2 * (j + 2) := by omega
      have c5 : 2 * j + 1 + 3 ≠ 1 := by omega
      rw [if_pos a1, if_pos a2, if_pos a3, if_neg b1, if_neg b2, c3, if_neg c5]
      rw [c4, d_even, d_even]
      simp

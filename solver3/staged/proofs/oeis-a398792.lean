import OMAStatements.S_oeis_a398792
import Mathlib

namespace OMA.S_oeis_a398792.Proof

open OMA.S_oeis_a398792

lemma collatz_add_even (y m : ℕ) (h : y % 2 = 0) : collatz (y + 2 * m) = collatz y + m := by
  have h' : (y + 2 * m) % 2 = 0 := by omega
  unfold collatz
  rw [if_pos h', if_pos h]; omega

lemma collatz_add_odd (y m : ℕ) (h : y % 2 = 1) :
    collatz (y + 2 * m) = collatz y + 3 * m := by
  have h' : ¬ (y + 2 * m) % 2 = 0 := by omega
  have h'' : ¬ y % 2 = 0 := by omega
  unfold collatz
  rw [if_neg h', if_neg h'']; omega

lemma oc_succ (n r : ℕ) :
    oddCount (n+1) r = oddCount n r + if (collatz^[n]) r % 2 = 1 then 1 else 0 := by
  unfold oddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma shift (i : ℕ) : ∀ k r : ℕ,
    (collatz^[i]) (r + 2^i * k) = (collatz^[i]) r + 3^(oddCount i r) * k ∧
      oddCount i (r + 2^i * k) = oddCount i r := by
  induction i with
  | zero => intro k r; simp [oddCount]
  | succ i ih =>
    intro k r
    obtain ⟨h1, h2⟩ := ih (2*k) r
    have e : r + 2^(i+1) * k = r + 2^i * (2*k) := by ring
    have e2 : 3 ^ oddCount i r * (2 * k) = 2 * (3 ^ oddCount i r * k) := by ring
    rw [e, Function.iterate_succ_apply', Function.iterate_succ_apply', oc_succ, oc_succ, h1, h2,
      e2]
    rcases Nat.mod_two_eq_zero_or_one ((collatz^[i]) r) with h | h
    · have h' : ((collatz^[i]) r + 2 * (3 ^ oddCount i r * k)) % 2 = 0 := by omega
      rw [collatz_add_even _ _ h]
      simp [h, h']
    · have h' : ((collatz^[i]) r + 2 * (3 ^ oddCount i r * k)) % 2 = 1 := by omega
      rw [collatz_add_odd _ _ h]
      simp [h, h', pow_succ]
      ring

end OMA.S_oeis_a398792.Proof

open OMA.S_oeis_a398792 OMA.S_oeis_a398792.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a398792.main := by
  intro n
  unfold a
  set S := (Finset.range (2 ^ n)).filter (fun r =>
    (collatz^[n]) r = (collatz^[n]) (r + 1) ∧ oddCount n r = oddCount n (r + 1)) with hS
  have hstep : ∀ r, ((collatz^[n]) r = (collatz^[n]) (r + 1) ∧
      oddCount n r = oddCount n (r + 1)) →
      ((collatz^[n+1]) r = (collatz^[n+1]) (r + 1) ∧
        oddCount (n+1) r = oddCount (n+1) (r + 1)) := by
    rintro r ⟨h1, h2⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', oc_succ, oc_succ, h1, h2]
    exact ⟨rfl, rfl⟩
  have hshift : ∀ r, ((collatz^[n]) r = (collatz^[n]) (r + 1) ∧
      oddCount n r = oddCount n (r + 1)) →
      ((collatz^[n]) (r + 2^n) = (collatz^[n]) (r + 2^n + 1) ∧
        oddCount n (r + 2^n) = oddCount n (r + 2^n + 1)) := by
    rintro r ⟨h1, h2⟩
    obtain ⟨a1, a2⟩ := shift n 1 r
    obtain ⟨b1, b2⟩ := shift n 1 (r+1)
    rw [mul_one] at a1 a2 b1 b2
    rw [show r + 2^n + 1 = r + 1 + 2^n by ring, a1, a2, b1, b2, h1, h2]
    exact ⟨rfl, rfl⟩
  have hsub : S ∪ S.image (· + 2^n) ⊆ (Finset.range (2 ^ (n+1))).filter (fun r =>
      (collatz^[n+1]) r = (collatz^[n+1]) (r + 1) ∧
        oddCount (n+1) r = oddCount (n+1) (r + 1)) := by
    intro r hr
    rw [Finset.mem_union] at hr
    rcases hr with hr | hr
    · rw [hS, Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by rw [pow_succ]; omega, hstep r hr.2⟩
    · obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.1 hr
      rw [hS, Finset.mem_filter, Finset.mem_range] at hr0
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by rw [pow_succ]; omega, hstep _ (hshift r0 hr0.2)⟩
  have hdisj : Disjoint S (S.image (· + 2^n)) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨r0, -, rfl⟩ := Finset.mem_image.1 hr'
    rw [hS, Finset.mem_filter, Finset.mem_range] at hr
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_left_injective (2^n))] at hcard
  omega

import OMAStatements.S_oeis_a047947
import Mathlib

namespace OMA.Aux047947
open OMA.S_oeis_a047947

lemma big (n k : ℕ) (hk : n * (n+1).factorial < k) : n + 1 ≤ widthMaximum k := by
  obtain ⟨M, hM⟩ : ∃ M, M = (n+1).factorial := ⟨_, rfl⟩
  rw [← hM] at hk
  have hMpos : 0 < M := by rw [hM]; exact Nat.factorial_pos _
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.range (n+1)).image (fun i => i * M) := ⟨_, rfl⟩
  have hcard : T.card = n + 1 := by
    rw [hT, Finset.card_image_of_injective _
      (fun a b h => Nat.eq_of_mul_eq_mul_right hMpos h), Finset.card_range]
  classical
  unfold widthMaximum
  rw [← hcard]
  apply Finset.le_sup (f := Finset.card)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
  · intro x hx
    rw [hT, Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_range] at hi ⊢
    have : i * M ≤ n * M := Nat.mul_le_mul_right M (by omega)
    omega
  · rw [hT, Finset.mem_image]
    exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  · intro p hp
    by_cases hpn : p ≤ n + 1
    · refine ⟨1, hp.one_lt, ?_⟩
      intro a ha
      rw [hT, Finset.mem_image] at ha
      obtain ⟨i, -, rfl⟩ := ha
      have hpM : p ∣ M := by rw [hM]; exact Nat.dvd_factorial hp.pos hpn
      have : (i * M) % p = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hpM i)
      rw [this]
      norm_num
    · have hlt : (T.image (· % p)).card < (Finset.range p).card := by
        rw [Finset.card_range]
        calc (T.image (· % p)).card ≤ T.card := Finset.card_image_le
          _ = n + 1 := hcard
          _ < p := by omega
      obtain ⟨r, hr, hr2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨r, Finset.mem_range.mp hr, fun a ha h => hr2 ?_⟩
      rw [Finset.mem_image]
      exact ⟨a, ha, h⟩

end OMA.Aux047947

open OMA.S_oeis_a047947 OMA.Aux047947 in
theorem OMA.solution : type_of% @OMA.S_oeis_a047947.main := by
  have hfin : ∀ n : ℕ, (widthsWithMaximum n).Finite := by
    intro n
    apply (Set.finite_Iic (n * (n+1).factorial)).subset
    rintro k ⟨-, hk⟩
    rw [Set.mem_Iic]
    by_contra h
    push Not at h
    have := big n k h
    omega
  refine ⟨fun n => (hfin n.1).toFinset.card, fun n => ⟨hfin n.1, rfl⟩, ?_⟩
  intro b hb
  funext n
  obtain ⟨h, hbn⟩ := hb n
  rw [hbn]

import OMAStatements.S_mo_498818
import Mathlib

namespace OMA.S_mo_498818.Proof
open OMA.S_mo_498818

theorem card_sup_dvd {G : Type} [Group G] (H K : Subgroup G) [K.Normal] :
    Nat.card (H ⊔ K : Subgroup G) ∣ Nat.card H * Nat.card K := by
  have h1 := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) K (H ⊔ K) bot_le le_sup_right
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, Subgroup.relIndex_sup_right] at h1
  rw [← h1, mul_comm]
  exact Nat.mul_dvd_mul (Subgroup.relIndex_dvd_card K H) dvd_rfl

theorem val_le {G : Type} [Group G] [Finite G] (p : ℕ) (hp : p.Prime) (H K : Subgroup G)
    [K.Normal] : padicValNat p (Nat.card (H ⊔ K : Subgroup G)) ≤
      padicValNat p (Nat.card H) + padicValNat p (Nat.card K) := by
  have : Fact p.Prime := ⟨hp⟩
  have hH : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hK : Nat.card K ≠ 0 := Nat.card_pos.ne'
  rw [← padicValNat.mul hH hK]
  exact (padicValNat_dvd_iff_le (mul_ne_zero hH hK)).1
    (pow_padicValNat_dvd.trans (card_sup_dvd H K))

theorem sInf_tri (A B C : Set ℕ∞) (h : ∀ x ∈ A, ∀ y ∈ B, ∃ z ∈ C, z ≤ x + y) :
    sInf C ≤ sInf A + sInf B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  obtain ⟨z, hz, hle⟩ := h _ (csInf_mem hA) _ (csInf_mem hB)
  exact (sInf_le hz).trans hle

end OMA.S_mo_498818.Proof

open OMA.S_mo_498818 OMA.S_mo_498818.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_498818.main := by
  intro G _ _ p hp a b c
  constructor
  · apply sInf_tri
    rintro x ⟨H1, hn1, ⟨h1, hh1, e1⟩, rfl⟩ y ⟨H2, hn2, ⟨h2, hh2, e2⟩, rfl⟩
    refine ⟨_, ⟨H1 ⊔ H2, inferInstance, ⟨h1 * h2, Subgroup.mul_mem_sup hh1 hh2, ?_⟩, rfl⟩, ?_⟩
    · rw [← e2, ← e1]
      group
    · exact_mod_cast val_le p hp H1 H2
  · apply sInf_tri
    rintro x ⟨H1, hn1, e1, rfl⟩ y ⟨H2, hn2, e2, rfl⟩
    refine ⟨_, ⟨H1 ⊔ H2, inferInstance, ?_, rfl⟩, ?_⟩
    · have : a * c⁻¹ = (a * b⁻¹) * (b * c⁻¹) := by group
      rw [this]
      exact Subgroup.mul_mem_sup e1 e2
    · exact_mod_cast val_le p hp H1 H2

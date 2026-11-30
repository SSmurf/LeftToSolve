import OMAStatements.S_mo_136781
import Mathlib

namespace OMA.S_mo_136781.Proof
open Real

lemma bern (B c γ : ℝ) (hB : 0 < B) (hc : -B ≤ c) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    (B + c) ^ γ ≤ B ^ γ * (1 + γ * (c / B)) := by
  have hs : -1 ≤ c / B := by
    rw [le_div_iff₀ hB]
    linarith
  have e : B + c = B * (1 + c / B) := by
    field_simp
  rw [e, Real.mul_rpow hB.le (by linarith)]
  exact mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self hs h0 h1)
    (Real.rpow_nonneg hB.le γ)

end OMA.S_mo_136781.Proof

open OMA.S_mo_136781 OMA.S_mo_136781.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_136781.main := by
  intro ι _ _ _ a b γ hγ0 hγ1 ha hb
  have hne : (Finset.univ.powerset.filter fun T : Finset ι => T.Nonempty).Nonempty :=
    ⟨Finset.univ, by simp⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ (score a b γ) hne
  have hSne : S.Nonempty := (Finset.mem_filter.1 hS).2
  have hmax' : ∀ T : Finset ι, T.Nonempty → score a b γ T ≤ score a b γ S := fun T hT =>
    hmax T (by simp [hT])
  refine ⟨S, hSne, hmax', ?_⟩
  have hA : 0 < ∑ i ∈ S, a i := Finset.sum_pos (fun i _ => ha i) hSne
  have hB : 0 < ∑ i ∈ S, b i := Finset.sum_pos (fun i _ => hb i) hSne
  have hBγ : 0 < (∑ i ∈ S, b i) ^ γ := Real.rpow_pos_of_pos hB γ
  have claim1 : ∀ i ∈ S, γ * (∑ i ∈ S, a i) * b i ≤ a i * ∑ i ∈ S, b i := by
    intro i hi
    by_cases hT : (S.erase i).Nonempty
    · have h1 := hmax' _ hT
      have eA : ∑ x ∈ S.erase i, a x = (∑ x ∈ S, a x) - a i := by
        rw [← Finset.sum_erase_add _ _ hi]
        ring
      have eB : ∑ x ∈ S.erase i, b x = (∑ x ∈ S, b x) - b i := by
        rw [← Finset.sum_erase_add _ _ hi]
        ring
      have hB' : 0 < (∑ x ∈ S, b x) - b i := by
        rw [← eB]
        exact Finset.sum_pos (fun i _ => hb i) hT
      rw [score, score, eA, eB, div_le_div_iff₀ (Real.rpow_pos_of_pos hB' γ) hBγ] at h1
      have h2 := bern (∑ x ∈ S, b x) (-b i) γ hB (by linarith [hb i]) hγ0.le hγ1.le
      rw [← sub_eq_add_neg] at h2
      have h3 : ((∑ x ∈ S, a x) - a i) * (∑ x ∈ S, b x) ^ γ ≤
          (∑ x ∈ S, a x) * ((∑ x ∈ S, b x) ^ γ * (1 + γ * (-b i / ∑ x ∈ S, b x))) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hA.le)
      have h4 : (∑ x ∈ S, a x) - a i ≤ (∑ x ∈ S, a x) * (1 + γ * (-b i / ∑ x ∈ S, b x)) := by
        have h5 : ((∑ x ∈ S, a x) - a i) * (∑ x ∈ S, b x) ^ γ ≤
            ((∑ x ∈ S, a x) * (1 + γ * (-b i / ∑ x ∈ S, b x))) * (∑ x ∈ S, b x) ^ γ := by
          linarith
        exact le_of_mul_le_mul_right h5 hBγ
      have h6 : (∑ x ∈ S, a x) * (γ * (b i / ∑ x ∈ S, b x)) ≤ a i := by
        have : (-b i / ∑ x ∈ S, b x) = -(b i / ∑ x ∈ S, b x) := neg_div _ _
        rw [this] at h4
        linarith
      have h7 : (∑ x ∈ S, a x) * (γ * (b i / ∑ x ∈ S, b x)) * (∑ x ∈ S, b x) ≤
          a i * ∑ x ∈ S, b x := mul_le_mul_of_nonneg_right h6 hB.le
      have h8 : (∑ x ∈ S, a x) * (γ * (b i / ∑ x ∈ S, b x)) * (∑ x ∈ S, b x) =
          γ * (∑ x ∈ S, a x) * b i := by
        field_simp
      linarith
    · have hS1 : S = {i} := by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hT
        rcases hT with h | h
        · exact absurd h hSne.ne_empty
        · exact h
      subst hS1
      simp only [Finset.sum_singleton]
      nlinarith [mul_pos (ha i) (hb i)]
  have claim2 : ∀ j ∉ S, a j * (∑ i ∈ S, b i) ≤ γ * (∑ i ∈ S, a i) * b j := by
    intro j hj
    by_contra hcon
    push Not at hcon
    have h1 := hmax' (insert j S) (Finset.insert_nonempty _ _)
    rw [score, score, Finset.sum_insert hj, Finset.sum_insert hj] at h1
    have hB' : 0 < b j + ∑ x ∈ S, b x := by linarith [hb j]
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hB' γ) hBγ] at h1
    have h2 := bern (∑ x ∈ S, b x) (b j) γ hB (by linarith [hb j]) hγ0.le hγ1.le
    rw [add_comm] at h2
    have h3 : (∑ x ∈ S, a x) * (b j + ∑ x ∈ S, b x) ^ γ ≤
        (∑ x ∈ S, a x) * ((∑ x ∈ S, b x) ^ γ * (1 + γ * (b j / ∑ x ∈ S, b x))) :=
      mul_le_mul_of_nonneg_left h2 hA.le
    have h4 : (a j + ∑ x ∈ S, a x) * (∑ x ∈ S, b x) ^ γ ≤
        ((∑ x ∈ S, a x) * (1 + γ * (b j / ∑ x ∈ S, b x))) * (∑ x ∈ S, b x) ^ γ := by
      linarith
    have h5 := le_of_mul_le_mul_right h4 hBγ
    have h6 : a j ≤ (∑ x ∈ S, a x) * (γ * (b j / ∑ x ∈ S, b x)) := by linarith
    have h7 : a j * (∑ x ∈ S, b x) ≤
        (∑ x ∈ S, a x) * (γ * (b j / ∑ x ∈ S, b x)) * (∑ x ∈ S, b x) :=
      mul_le_mul_of_nonneg_right h6 hB.le
    have h8 : (∑ x ∈ S, a x) * (γ * (b j / ∑ x ∈ S, b x)) * (∑ x ∈ S, b x) =
        γ * (∑ x ∈ S, a x) * b j := by
      field_simp
    linarith
  intro i hi j hj
  have c1 := claim1 i hi
  have c2 := claim2 j hj
  rw [div_le_div_iff₀ (hb j) (hb i)]
  have h9 : a j * b i * (∑ x ∈ S, b x) ≤ a i * b j * (∑ x ∈ S, b x) := by
    nlinarith [mul_le_mul_of_nonneg_right c2 (hb i).le, mul_le_mul_of_nonneg_right c1 (hb j).le]
  exact le_of_mul_le_mul_right h9 hB

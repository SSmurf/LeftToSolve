import OMAStatements.S_arxiv_2403_09497
import Mathlib

namespace OMA.S_arxiv_2403_09497.Proof

open OMA.S_arxiv_2403_09497

lemma hockey (t D : ℕ) :
    ∑ d ∈ Finset.range (D+1), (t+d).choose t = (t+D+1).choose (t+1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, ih, show t + (D+1) + 1 = (t + D + 1) + 1 by ring,
      Nat.choose_succ_succ (t+D+1) t, show t + (D+1) = t + D + 1 by ring]
    ring

lemma icc_sum (t J I : ℕ) (h : J ≤ I) :
    ∑ m ∈ Finset.Icc J I, (t + (m - J)).choose t = (t + 1 + (I - J)).choose (t+1) := by
  have hI : Finset.Icc J I = Finset.Ico J (I+1) := by ext m; simp
  rw [hI, Finset.sum_Ico_eq_sum_range, show I + 1 - J = (I - J) + 1 by omega]
  simp only [Nat.add_sub_cancel_left]
  rw [hockey, Nat.add_right_comm]

lemma step (n : ℕ) (a : Fin n → ℕ) (t : ℕ) : ∀ i : Fin n,
    ((sigma n)^[t+1] a) i
      = ∑ j ∈ Finset.Iic i, a j * Nat.choose (t + ((i : ℕ) - (j : ℕ))) t := by
  induction t with
  | zero => intro i; simp [sigma]
  | succ t ih =>
    intro i
    rw [Function.iterate_succ_apply']
    show ∑ l ∈ Finset.Iic i, ((sigma n)^[t+1] a) l = _
    simp only [ih]
    have hcomm := Finset.sum_comm' (s := Finset.Iic i) (t := fun l => Finset.Iic l)
      (s' := fun j => Finset.Icc j i) (t' := Finset.Iic i)
      (f := fun l j => a j * (t + ((l : ℕ) - (j : ℕ))).choose t)
      (by
        intro l j
        simp only [Finset.mem_Iic, Finset.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1⟩, h2.trans h1⟩
        · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h2, h1⟩)
    rw [hcomm]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [← Finset.mul_sum]
    congr 1
    have hji : (j : ℕ) ≤ i := Fin.le_def.1 (Finset.mem_Iic.1 hj)
    rw [← icc_sum t j i hji, ← Fin.map_valEmbedding_Icc, Finset.sum_map]
    rfl

end OMA.S_arxiv_2403_09497.Proof

open OMA.S_arxiv_2403_09497 OMA.S_arxiv_2403_09497.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_09497.main := by
  intro n a t ht i
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simpa using step n a s i

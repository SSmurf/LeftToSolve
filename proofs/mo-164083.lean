import OMAStatements.S_mo_164083
import Mathlib

namespace OMA.Aux164083
open OMA.S_mo_164083

lemma le_upper {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) : F i t ≤ upper F i t :=
  Finset.le_sup' (fun j => F j t) (Finset.mem_Ici.mpr le_rfl)

lemma lower_le {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) : lower F i t ≤ F i t :=
  Finset.inf'_le (fun j => F j t) (Finset.mem_Iic.mpr le_rfl)

lemma upper_eq {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) :
    ∃ j, i ≤ j ∧ upper F i t = F j t := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_sup'
    (⟨i, Finset.mem_Ici.mpr le_rfl⟩ : (Finset.Ici i).Nonempty) (fun j => F j t)
  exact ⟨j, Finset.mem_Ici.mp hj, h⟩

lemma lower_eq {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) :
    ∃ j, j ≤ i ∧ lower F i t = F j t := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf'
    (⟨i, Finset.mem_Iic.mpr le_rfl⟩ : (Finset.Iic i).Nonempty) (fun j => F j t)
  exact ⟨j, Finset.mem_Iic.mp hj, h⟩

lemma upper_anti {n : ℕ} (F : Rows n) (t : Fin (n + 1)) {i i' : Fin (n + 1)} (h : i ≤ i') :
    upper F i' t ≤ upper F i t := by
  obtain ⟨j, hj, e⟩ := upper_eq F i' t
  rw [e]
  exact Finset.le_sup' (fun j => F j t) (Finset.mem_Ici.mpr (h.trans hj))

lemma lower_anti {n : ℕ} (F : Rows n) (t : Fin (n + 1)) {i i' : Fin (n + 1)} (h : i ≤ i') :
    lower F i' t ≤ lower F i t := by
  obtain ⟨j, hj, e⟩ := lower_eq F i t
  rw [e]
  exact Finset.inf'_le (fun j => F j t) (Finset.mem_Iic.mpr (hj.trans h))

lemma upper_mono_t {n : ℕ} (F : Rows n) (i : Fin (n + 1)) (hF : ∀ i, Monotone (F i))
    {s t : Fin (n + 1)} (h : s ≤ t) : upper F i s ≤ upper F i t := by
  obtain ⟨j, hj, e⟩ := upper_eq F i s
  rw [e]
  exact (hF j h).trans (Finset.le_sup' (fun j => F j t) (Finset.mem_Ici.mpr hj))

lemma lower_mono_t {n : ℕ} (F : Rows n) (i : Fin (n + 1)) (hF : ∀ i, Monotone (F i))
    {s t : Fin (n + 1)} (h : s ≤ t) : lower F i s ≤ lower F i t := by
  obtain ⟨j, hj, e⟩ := lower_eq F i t
  rw [e]
  exact (Finset.inf'_le (fun j => F j s) (Finset.mem_Iic.mpr hj)).trans (hF j h)

lemma key {n : ℕ} (F : Rows n) (ε : ℝ)
    (h : ∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) : Within F (project F) ε := by
  intro i t
  obtain ⟨j, hj, ej⟩ := upper_eq F i t
  obtain ⟨k, hk, ek⟩ := lower_eq F i t
  have h1 := h i j t hj
  have h2 := h k i t hk
  have h3 := le_upper F i t
  have h4 := lower_le F i t
  show |F i t - (upper F i t + lower F i t) / 2| ≤ ε
  rw [abs_le]
  constructor <;> linarith

end OMA.Aux164083

open OMA.S_mo_164083 OMA.Aux164083 in
theorem OMA.solution : type_of% @OMA.S_mo_164083.main := by
  intro n F hF
  obtain ⟨hb, hm, hl⟩ := hF
  have hanti : StochMonotone (project F) := by
    intro t i i' h
    show (upper F i' t + lower F i' t) / 2 ≤ (upper F i t + lower F i t) / 2
    have := upper_anti F t h
    have := lower_anti F t h
    linarith
  refine ⟨⟨?_, ?_, ?_⟩, hanti, ?_⟩
  · intro i t
    obtain ⟨j, hj, ej⟩ := upper_eq F i t
    obtain ⟨k, hk, ek⟩ := lower_eq F i t
    show 0 ≤ (upper F i t + lower F i t) / 2 ∧ (upper F i t + lower F i t) / 2 ≤ 1
    rw [ej, ek]
    have := hb j t
    have := hb k t
    constructor <;> linarith
  · intro i s t h
    show (upper F i s + lower F i s) / 2 ≤ (upper F i t + lower F i t) / 2
    have := upper_mono_t F i hm h
    have := lower_mono_t F i hm h
    linarith
  · intro i
    obtain ⟨j, hj, ej⟩ := upper_eq F i (Fin.last n)
    obtain ⟨k, hk, ek⟩ := lower_eq F i (Fin.last n)
    show (upper F i (Fin.last n) + lower F i (Fin.last n)) / 2 = 1
    rw [ej, ek, hl, hl]
    norm_num
  · intro ε hε
    refine ⟨⟨key F ε, ?_⟩, ?_⟩
    · intro hw i j t hij
      have h1 := abs_le.mp (hw i t)
      have h2 := abs_le.mp (hw j t)
      have h3 : project F j t ≤ project F i t := hanti t hij
      linarith
    · intro G hG hGm hw
      apply key
      intro i j t hij
      have h1 := abs_le.mp (hw i t)
      have h2 := abs_le.mp (hw j t)
      have h3 : G j t ≤ G i t := hGm t hij
      linarith

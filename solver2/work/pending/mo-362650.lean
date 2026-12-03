import OMAStatements.S_mo_362650
import Mathlib

namespace OMA.Aux362650

open MeasureTheory OMA.S_mo_362650

theorem smallU {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (hne : Ω.Nonempty) (ε : ℝ)
    (hε : 0 < ε) : ∃ x ∈ Ω, u Ω x < ε := by
  by_cases hf : (frontier Ω).Nonempty
  · obtain ⟨b, hb⟩ := hf
    have hbc : b ∈ closure Ω := frontier_subset_closure hb
    obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1 hbc ε hε
    refine ⟨x, hx, lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hb) ?_⟩
    rwa [dist_comm]
  · rw [Set.not_nonempty_iff_eq_empty] at hf
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ?_⟩
    unfold u
    rw [hf, Metric.infDist_empty]
    exact hε

theorem posW {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen Ω) (hne : Ω.Nonempty)
    (ε : ℝ) (hε : 0 < ε) : 0 < volume (Ω ∩ {x | u Ω x < ε}) := by
  have hopen : IsOpen (Ω ∩ {x | u Ω x < ε}) :=
    hO.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
  obtain ⟨x, hx, hux⟩ := smallU Ω hne ε hε
  exact hopen.measure_pos volume ⟨x, hx, hux⟩

theorem eps (c : ℝ) (hc : 0 ≤ c) :
    0 < 1 / (c + 1) ∧ 1 / (c + 1) ≤ 1 ∧ c * (1 / (c + 1)) < 1 := by
  have h1 : 0 < c + 1 := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one h1]; linarith
  · rw [mul_one_div, div_lt_one h1]; linarith

end OMA.Aux362650

open OMA.Aux362650 OMA.S_mo_362650 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362650.main) := by
  rintro ⟨n, Ω, hO, -, hne, h⟩
  have h1 : MemLp (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) ⊤ (volume.restrict Ω) :=
    memLp_top_const 1
  rcases h with ⟨p, -, -, hclaim⟩ | hclaim
  · obtain ⟨-, c, hc0, hae⟩ := (hclaim (fun _ => 1)).2 h1
    rw [ae_restrict_iff' hO.measurableSet] at hae
    obtain ⟨e0, e1, e2⟩ := eps c hc0
    have hpos := posW Ω hO hne (1 / (c + 1)) e0
    have hzero : volume (Ω ∩ {x | u Ω x < 1 / (c + 1)}) = 0 := by
      apply measure_mono_null _ (ae_iff.1 hae)
      rintro x ⟨hx, hux⟩
      simp only [Set.mem_setOf_eq] at hux ⊢
      intro hcon
      have h2 := hcon hx
      rw [abs_one] at h2
      have hu0 : 0 ≤ u Ω x := Metric.infDist_nonneg
      have h3 : u Ω x ^ 2 ≤ 1 / (c + 1) := by
        have := mul_le_mul hux.le (hux.le.trans e1) hu0 e0.le
        rw [mul_one] at this
        rw [sq]; exact this
      have h4 : c * u Ω x ^ 2 ≤ c * (1 / (c + 1)) := mul_le_mul_of_nonneg_left h3 hc0
      linarith
    rw [hzero] at hpos
    exact lt_irrefl _ hpos
  · obtain ⟨f, -, -, ⟨c, hc0, hfc⟩, hae⟩ := (hclaim (fun _ => 1)).1 h1
    rw [Filter.EventuallyEq, ae_restrict_iff' hO.measurableSet] at hae
    obtain ⟨e0, e1, e2⟩ := eps c hc0
    have hpos := posW Ω hO hne (1 / (c + 1)) e0
    have hzero : volume (Ω ∩ {x | u Ω x < 1 / (c + 1)}) = 0 := by
      apply measure_mono_null _ (ae_iff.1 hae)
      rintro x ⟨hx, hux⟩
      simp only [Set.mem_setOf_eq] at hux ⊢
      intro hcon
      have h2 := hcon hx
      have h3 := hfc x hx
      rw [← h2, abs_one] at h3
      have h4 : c * u Ω x ≤ c * (1 / (c + 1)) := mul_le_mul_of_nonneg_left hux.le hc0
      linarith
    rw [hzero] at hpos
    exact lt_irrefl _ hpos

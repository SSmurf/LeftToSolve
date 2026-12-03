import OMAStatements.S_mo_296411
import Mathlib

namespace OMA.S_mo_296411.Proof
open OMA.S_mo_296411

def P (v : Fin 8 → ℤ) : Prop :=
  ((∀ i, Even (v i)) ∨ (∀ i, Odd (v i))) ∧ (∑ i, v i) % 4 = 0 ∧ ∑ i, v i ^ 2 = 8

instance : DecidablePred P := fun v => by unfold P; infer_instance

def Co : Finset (Fin 8 → ℤ) := Fintype.piFinset fun _ => {-1, 1}
def Ce : Finset (Fin 8 → ℤ) := Fintype.piFinset fun _ => {-2, 0, 2}

set_option maxRecDepth 100000 in
theorem cardO : (Co.filter P).card = 128 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cardE : (Ce.filter P).card = 112 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sumO : ∑ v ∈ (Co.filter P).filter lastNonzeroPos, v = ![0, 0, 0, 0, 0, 0, 0, 64] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sumE : ∑ v ∈ (Ce.filter P).filter lastNonzeroPos, v = ![0, 4, 8, 12, 16, 20, 24, 28] := by
  decide +kernel

theorem roots_eq : roots = Co.filter P ∪ Ce.filter P := by
  ext v
  simp only [roots, cube, Co, Ce, Finset.mem_filter, Finset.mem_union, Fintype.mem_piFinset,
    Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, hP⟩
    rcases hP.1 with he | ho
    · refine Or.inr ⟨fun i => ?_, hP⟩
      obtain ⟨r, hr⟩ := he i
      have := hc i
      omega
    · refine Or.inl ⟨fun i => ?_, hP⟩
      obtain ⟨r, hr⟩ := ho i
      have := hc i
      omega
  · rintro (⟨hc, hP⟩ | ⟨hc, hP⟩)
    · refine ⟨fun i => ?_, hP⟩
      have := hc i
      omega
    · refine ⟨fun i => ?_, hP⟩
      have := hc i
      omega

theorem disj : Disjoint (Co.filter P) (Ce.filter P) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [Co, Ce, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
    Finset.mem_singleton] at h1 h2
  have := h1.1 0
  have := h2.1 0
  omega

end OMA.S_mo_296411.Proof

open OMA.S_mo_296411 OMA.S_mo_296411.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_296411.main := by
  constructor
  · rw [roots_eq, Finset.card_union_of_disjoint disj, cardO, cardE]
  · rw [roots_eq, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter disj), sumO, sumE]
    funext i
    fin_cases i <;> rfl

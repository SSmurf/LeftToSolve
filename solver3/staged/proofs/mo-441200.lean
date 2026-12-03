import OMAStatements.S_mo_441200
import Mathlib

namespace OMA.S_mo_441200.Proof

open OMA.S_mo_441200

def pr : Fin 15 → Fin 6 := ![0, 0, 1, 1, 0, 0, 1, 0, 1, 2, 2, 2, 4, 3, 3]

def pc : Fin 15 → Fin 6 := ![1, 2, 2, 3, 3, 4, 4, 5, 5, 4, 5, 3, 5, 4, 5]

def sg : Fin 15 → ℤ := ![1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1]

/-- Signed elementary antisymmetric integer matrices. -/
def xZ (n : ℕ) : Matrix (Fin 6) (Fin 6) ℤ :=
  if h : 1 ≤ n ∧ n ≤ 15 then
    Matrix.of fun a b =>
      if a = pr ⟨n - 1, by omega⟩ ∧ b = pc ⟨n - 1, by omega⟩ then sg ⟨n - 1, by omega⟩
      else if a = pc ⟨n - 1, by omega⟩ ∧ b = pr ⟨n - 1, by omega⟩ then -sg ⟨n - 1, by omega⟩
      else 0
  else 0

noncomputable def x (n : ℕ) : Matrix (Fin 6) (Fin 6) ℂ := (Int.castRingHom ℂ).mapMatrix (xZ n)

theorem zT : ∀ i ∈ Finset.Icc 1 15, (xZ i).transpose = -(xZ i) := by decide +kernel

theorem zTriples : ∀ t ∈ triples,
    xZ t.1 * xZ t.2.1 - xZ t.2.1 * xZ t.1 = xZ t.2.2 ∧
    xZ t.2.1 * xZ t.2.2 - xZ t.2.2 * xZ t.2.1 = xZ t.1 ∧
    xZ t.2.2 * xZ t.1 - xZ t.1 * xZ t.2.2 = xZ t.2.1 := by decide +kernel

theorem zComm : ∀ i ∈ Finset.Icc 1 15, ∀ j ∈ Finset.Icc 1 15,
    ¬ (∃ t ∈ triples, (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) ∧ (j = t.1 ∨ j = t.2.1 ∨ j = t.2.2)) →
      xZ i * xZ j - xZ j * xZ i = 0 := by decide +kernel

theorem zEntry : ∀ i j : Fin 15, xZ (j.val + 1) (pr i) (pc i) = if i = j then sg i else 0 := by
  decide +kernel

theorem sg_ne : ∀ i : Fin 15, sg i ≠ 0 := by decide

end OMA.S_mo_441200.Proof

open OMA.S_mo_441200 OMA.S_mo_441200.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_441200.main := by
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h := zT i hi
    unfold x
    rw [← map_neg, ← h, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.transpose_map]
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrFun (congrFun hg (pr i)) (pc i)
    have h2 : ∀ j : Fin 15, x (j.val + 1) (pr i) (pc i) = if i = j then (sg i : ℂ) else 0 := by
      intro j
      have := zEntry i j
      unfold x
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, this]
      split_ifs <;> simp
    simp only [Matrix.sum_apply, Matrix.smul_apply, h2, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.zero_apply] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd (by exact_mod_cast h) (sg_ne i)
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := zTriples t ht
    unfold x
    refine ⟨?_, ?_, ?_⟩
    · rw [← map_mul, ← map_mul, ← map_sub, h1]
    · rw [← map_mul, ← map_mul, ← map_sub, h2]
    · rw [← map_mul, ← map_mul, ← map_sub, h3]
  · intro i hi j hj hn
    have h := zComm i hi j hj hn
    unfold x
    rw [← map_mul, ← map_mul, ← map_sub, h, map_zero]

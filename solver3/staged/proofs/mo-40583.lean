import OMAStatements.S_mo_40583
import Mathlib

namespace OMA.S_mo_40583.Proof
open OMA.S_mo_40583

def mk (d i j : ℕ) (h : i + j ≤ d) : Cell d := ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩

@[simp] theorem mk_fst (d i j : ℕ) (h : i + j ≤ d) : (mk d i j h).val.1.val = i := rfl
@[simp] theorem mk_snd (d i j : ℕ) (h : i + j ≤ d) : (mk d i j h).val.2.val = j := rfl

def L3 : List (Cell 3) :=
  [mk 3 0 0 (by omega), mk 3 0 1 (by omega), mk 3 0 2 (by omega), mk 3 0 3 (by omega),
   mk 3 1 0 (by omega), mk 3 1 1 (by omega), mk 3 1 2 (by omega), mk 3 2 0 (by omega),
   mk 3 2 1 (by omega), mk 3 3 0 (by omega)]

def L2 : List (Cell 2) :=
  [mk 2 0 0 (by omega), mk 2 0 1 (by omega), mk 2 0 2 (by omega), mk 2 1 0 (by omega),
   mk 2 1 1 (by omega), mk 2 2 0 (by omega)]

theorem univ3 : (Finset.univ : Finset (Cell 3)) = L3.toFinset := by decide
theorem nodup3 : L3.Nodup := by decide
theorem univ2 : (Finset.univ : Finset (Cell 2)) = L2.toFinset := by decide
theorem nodup2 : L2.Nodup := by decide

theorem sum3 (F : Cell 3 → ℕ) : ∑ c, F c = (L3.map F).sum := by
  rw [univ3, List.sum_toFinset _ nodup3]

theorem sum2 (F : Cell 2 → ℕ) : ∑ c, F c = (L2.map F).sum := by
  rw [univ2, List.sum_toFinset _ nodup2]

theorem inj3 : Function.Injective (fun α : Cell 3 → ℕ => L3.map α) := by
  intro α β h
  funext c
  exact List.map_inj_left.1 h c (by rw [← List.mem_toFinset, ← univ3]; exact Finset.mem_univ c)

theorem inj2 : Function.Injective (fun α : Cell 2 → ℕ => L2.map α) := by
  intro α β h
  funext c
  exact List.map_inj_left.1 h c (by rw [← List.mem_toFinset, ← univ2]; exact Finset.mem_univ c)

def S4 : Finset (List ℕ) :=
  {[0,0,0,0,0,2,0,0,0,0], [0,0,1,0,0,0,0,1,0,0], [0,1,0,0,0,0,0,0,1,0], [0,0,0,0,1,0,1,0,0,0]}

def S5 : Finset (List ℕ) :=
  {[1,0,0,0,2,0], [1,0,1,0,0,1], [0,1,0,1,1,0], [0,2,0,0,0,1], [0,0,1,2,0,0]}

def ofL2 (l : List ℕ) : Cell 2 → ℕ := fun c => l.getD (L2.idxOf c) 0

theorem cls3 (a00 a01 a02 a03 a10 a11 a12 a20 a21 a30 : ℕ)
    (h1 : a10 + a11 + a12 + 2 * a20 + 2 * a21 + 3 * a30 = 2)
    (h2 : a01 + 2 * a02 + 3 * a03 + a11 + 2 * a12 + a21 = 2)
    (h3 : a00 + a01 + a02 + a03 + a10 + a11 + a12 + a20 + a21 + a30 = 2) :
    (a00 = 0 ∧ a01 = 0 ∧ a02 = 0 ∧ a03 = 0 ∧ a10 = 0 ∧ a11 = 2 ∧ a12 = 0 ∧ a20 = 0 ∧ a21 = 0 ∧ a30 = 0) ∨
    (a00 = 0 ∧ a01 = 0 ∧ a02 = 1 ∧ a03 = 0 ∧ a10 = 0 ∧ a11 = 0 ∧ a12 = 0 ∧ a20 = 1 ∧ a21 = 0 ∧ a30 = 0) ∨
    (a00 = 0 ∧ a01 = 1 ∧ a02 = 0 ∧ a03 = 0 ∧ a10 = 0 ∧ a11 = 0 ∧ a12 = 0 ∧ a20 = 0 ∧ a21 = 1 ∧ a30 = 0) ∨
    (a00 = 0 ∧ a01 = 0 ∧ a02 = 0 ∧ a03 = 0 ∧ a10 = 1 ∧ a11 = 0 ∧ a12 = 1 ∧ a20 = 0 ∧ a21 = 0 ∧ a30 = 0) := by
  have b30 : a30 = 0 := by omega
  have b03 : a03 = 0 := by omega
  have b20 : a20 ≤ 1 := by omega
  have b21 : a21 ≤ 1 := by omega
  have b02 : a02 ≤ 1 := by omega
  have b12 : a12 ≤ 1 := by omega
  have b10 : a10 ≤ 2 := by omega
  have b11 : a11 ≤ 2 := by omega
  have b01 : a01 ≤ 2 := by omega
  subst b30 b03
  interval_cases a20 <;> interval_cases a21 <;> interval_cases a12 <;> interval_cases a10 <;>
    interval_cases a11 <;> omega

theorem cls2 (a00 a01 a02 a10 a11 a20 : ℕ)
    (h1 : a10 + a11 + 2 * a20 = 2)
    (h2 : a01 + 2 * a02 + a11 = 2)
    (h3 : a00 + a01 + a02 + a10 + a11 + a20 = 3) :
    (a00 = 1 ∧ a01 = 0 ∧ a02 = 0 ∧ a10 = 0 ∧ a11 = 2 ∧ a20 = 0) ∨
    (a00 = 1 ∧ a01 = 0 ∧ a02 = 1 ∧ a10 = 0 ∧ a11 = 0 ∧ a20 = 1) ∨
    (a00 = 0 ∧ a01 = 1 ∧ a02 = 0 ∧ a10 = 1 ∧ a11 = 1 ∧ a20 = 0) ∨
    (a00 = 0 ∧ a01 = 2 ∧ a02 = 0 ∧ a10 = 0 ∧ a11 = 0 ∧ a20 = 1) ∨
    (a00 = 0 ∧ a01 = 0 ∧ a02 = 1 ∧ a10 = 2 ∧ a11 = 0 ∧ a20 = 0) := by
  have b20 : a20 ≤ 1 := by omega
  have b02 : a02 ≤ 1 := by omega
  have b10 : a10 ≤ 2 := by omega
  have b11 : a11 ≤ 2 := by omega
  interval_cases a20 <;> interval_cases a02 <;> interval_cases a10 <;> interval_cases a11 <;> omega

theorem up3 : (Sol 3 2 2 2).ncard ≤ 4 := by
  rw [← Set.ncard_image_of_injective _ inj3]
  have hsub : (fun α : Cell 3 → ℕ => L3.map α) '' Sol 3 2 2 2 ⊆ ↑(S4 : Finset (List ℕ)) := by
    rintro _ ⟨α, ⟨h1, h2, h3⟩, rfl⟩
    rw [sum3] at h1 h2 h3
    simp only [L3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mk_fst, mk_snd] at h1 h2 h3
    simp only [L3, List.map_cons, List.map_nil, S4, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, List.cons.injEq, and_true]
    refine cls3 _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ <;> omega
  calc _ ≤ (↑S4 : Set (List ℕ)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = S4.card := Set.ncard_coe_finset _
    _ ≤ 4 := by decide

theorem low2 : 5 ≤ (Sol 2 3 2 2).ncard := by
  rw [← Set.ncard_image_of_injective _ inj2]
  have hsub : (↑(S5 : Finset (List ℕ)) : Set (List ℕ)) ⊆
      (fun α : Cell 2 → ℕ => L2.map α) '' Sol 2 3 2 2 := by
    intro l hl
    simp only [S5, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hl
    refine ⟨ofL2 l, ?_, ?_⟩
    · show ∑ c, c.val.1.val * ofL2 l c = 2 ∧ ∑ c, c.val.2.val * ofL2 l c = 2 ∧ ∑ c, ofL2 l c = 3
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases hl with rfl | rfl | rfl | rfl | rfl <;> decide
  have hfin : ((fun α : Cell 2 → ℕ => L2.map α) '' Sol 2 3 2 2).Finite := by
    refine (Finset.finite_toSet S5).subset ?_
    rintro _ ⟨α, ⟨h1, h2, h3⟩, rfl⟩
    rw [sum2] at h1 h2 h3
    simp only [L2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mk_fst, mk_snd] at h1 h2 h3
    simp only [L2, List.map_cons, List.map_nil, S5, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, List.cons.injEq, and_true]
    refine cls2 _ _ _ _ _ _ ?_ ?_ ?_ <;> omega
  calc 5 = S5.card := by decide
    _ = (↑S5 : Set (List ℕ)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

end OMA.S_mo_40583.Proof

open OMA.S_mo_40583 OMA.S_mo_40583.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_40583.main := by
  intro h
  have h1 := h 2 3 2 2
  have h2 := up3
  have h3 := low2
  unfold omega at h1
  omega

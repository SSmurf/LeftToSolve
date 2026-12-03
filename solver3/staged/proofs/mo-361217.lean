import OMAStatements.S_mo_361217
import Mathlib

namespace OMA.S_mo_361217.Proof

open OMA.S_mo_361217

def L1 : List (Fin 8) :=
  [0, 4, 3, 4, 5, 3, 1, 6, 5, 2, 4, 0, 3, 5, 4, 2, 3, 5, 2, 6, 1, 0, 1, 2, 3, 4, 5, 7, 2, 3, 1, 3,
    7, 1, 6, 5, 6, 4, 1, 0, 7, 6, 2, 4, 7, 1, 0, 3, 6, 0, 3, 2, 7, 2, 0, 2, 6, 5, 0, 5, 2, 5, 1, 7,
    1, 0, 1, 4, 7, 1, 3, 6, 1, 5, 4, 5, 7, 2, 4, 3, 0, 3, 2, 3, 7, 0, 1, 7, 0, 2, 3, 6, 0, 6, 4, 6,
    0, 7, 1, 4, 1, 3, 5, 6, 7, 2, 6, 1, 3, 0, 4, 5, 4, 2, 7, 1, 3, 6, 7, 6, 2, 5, 2, 0, 1, 4, 3, 5,
    3, 4, 2, 7, 1, 6, 3, 6, 4, 1, 5, 6, 2, 7, 5, 2, 7, 4, 2, 5, 6, 4, 0, 3, 0, 6, 2, 0, 2, 7, 0, 5,
    1, 3, 5, 0, 7, 0, 6, 4, 6, 5, 3, 4, 2, 1, 0, 7, 0, 1, 3, 4, 5, 7, 6, 0, 4, 1, 3, 1, 5, 1, 3, 4,
    5, 0, 5, 7, 2, 5, 0, 7, 1, 4, 5, 2, 7, 6, 7, 0, 2, 1, 3, 4, 6, 4, 0, 3, 7, 3, 4, 7, 6, 5, 2, 6,
    1, 0, 6, 0, 2, 6, 1, 7, 2, 4, 2, 3, 6, 7, 4, 5, 1, 5, 2, 4, 0, 6, 7, 5, 1, 5, 6, 3, 4, 7, 3, 7]

def K1 : List ℕ :=
  [0, 1, 17, 25, 9, 41, 33, 35, 99, 67, 71, 87, 86, 94, 126, 110, 106, 98, 66, 70, 6, 4, 5, 7, 3, 11, 27, 59, 187, 191, 183, 181,
    189, 61, 63, 127, 95, 31, 15, 13, 12, 140, 204, 200, 216, 88, 90, 91, 83, 19, 18, 26, 30, 158, 154, 155, 159, 223, 255, 254, 222, 218, 250, 248,
    120, 122, 123, 121, 105, 233, 235, 227, 163, 161, 129, 145, 177, 49, 53, 37, 45, 44, 36, 32, 40, 168, 169, 171, 43, 42, 46, 38, 102, 103, 39, 55,
    119, 118, 246, 244, 228, 230, 238, 206, 142, 14, 10, 74, 72, 64, 65, 81, 113, 97, 101, 229, 231, 239, 175, 47, 111, 107, 75, 79, 78, 76, 92, 84,
    116, 124, 108, 104, 232, 234, 170, 162, 226, 242, 240, 208, 144, 148, 20, 52, 48, 176, 160, 164, 132, 196, 212, 213, 221, 220, 156, 152, 153, 157, 29, 28,
    60, 62, 54, 22, 23, 151, 150, 214, 198, 134, 166, 174, 190, 186, 184, 185, 57, 56, 58, 50, 34, 2, 130, 194, 195, 211, 209, 217, 219, 251, 249, 241,
    225, 193, 192, 224, 96, 100, 68, 69, 197, 199, 215, 247, 243, 115, 51, 179, 178, 182, 180, 188, 172, 236, 252, 253, 245, 117, 125, 109, 237, 173, 141, 137,
    201, 203, 202, 138, 139, 143, 207, 205, 77, 73, 89, 93, 85, 21, 149, 133, 165, 167, 135, 131, 147, 146, 210, 82, 114, 112, 80, 16, 24, 8, 136, 128,
    0]

def L2 : List (Fin 8) :=
  [3, 6, 3, 7, 0, 3, 1, 0, 2, 4, 1, 7, 2, 7, 4, 5, 0, 1, 3, 4, 2, 1, 6, 7, 4, 3, 7, 5, 2, 3, 2, 5,
    0, 2, 6, 7, 2, 7, 0, 5, 3, 1, 3, 5, 6, 3, 6, 1, 4, 5, 7, 4, 2, 6, 4, 6, 1, 2, 6, 5, 0, 2, 4, 3,
    2, 7, 5, 7, 6, 0, 3, 2, 6, 4, 0, 7, 1, 7, 2, 3, 4, 5, 3, 1, 7, 1, 6, 5, 6, 4, 0, 2, 6, 5, 0, 2,
    6, 1, 6, 4, 3, 5, 1, 7, 0, 2, 5, 7, 4, 5, 6, 2, 6, 0, 2, 1, 2, 7, 2, 4, 3, 6, 3, 0, 2, 5, 6, 0,
    3, 4, 3, 1, 5, 0, 5, 4, 3, 1, 6, 5, 1, 0, 1, 7, 4, 7, 6, 4, 1, 5, 4, 0, 2, 3, 0, 5, 0, 1, 5, 0,
    4, 7, 5, 6, 3, 1, 3, 2, 4, 2, 1, 2, 7, 0, 2, 0, 5, 1, 4, 3, 7, 4, 0, 4, 7, 6, 0, 4, 1, 5, 7, 5,
    0, 7, 6, 1, 0, 2, 3, 1, 0, 2, 7, 3, 0, 4, 6, 7, 0, 3, 5, 7, 4, 6, 3, 6, 2, 6, 4, 3, 2, 3, 5, 7,
    3, 1, 5, 2, 4, 3, 5, 7, 1, 6, 7, 3, 5, 7, 6, 5, 0, 1, 6, 1, 2, 1, 6, 1, 4, 0, 1, 4, 7, 5, 0, 4]

def K2 : List ℕ :=
  [0, 8, 72, 64, 192, 193, 201, 203, 202, 206, 222, 220, 92, 88, 216, 200, 232, 233, 235, 227, 243, 247, 245, 181, 53, 37, 45, 173, 141, 137, 129, 133,
    165, 164, 160, 224, 96, 100, 228, 229, 197, 205, 207, 199, 231, 167, 175, 239, 237, 253, 221, 93, 77, 73, 9, 25, 89, 91, 95, 31, 63, 62, 58, 42,
    34, 38, 166, 134, 6, 70, 71, 79, 75, 11, 27, 26, 154, 152, 24, 28, 20, 4, 36, 44, 46, 174, 172, 236, 204, 140, 156, 157, 153, 217, 249, 248,
    252, 188, 190, 254, 238, 230, 198, 196, 68, 69, 65, 97, 225, 241, 209, 145, 149, 213, 212, 208, 210, 214, 86, 82, 66, 74, 10, 2, 3, 7, 39, 103,
    102, 110, 126, 118, 116, 84, 85, 117, 101, 109, 111, 47, 15, 13, 12, 14, 142, 158, 30, 94, 78, 76, 108, 124, 125, 121, 113, 112, 80, 81, 83, 115,
    114, 98, 226, 194, 130, 138, 136, 128, 132, 148, 144, 146, 150, 22, 23, 19, 18, 50, 48, 32, 40, 168, 184, 185, 169, 41, 105, 104, 120, 122, 90, 218,
    250, 251, 123, 59, 57, 56, 60, 52, 54, 55, 51, 179, 187, 186, 170, 234, 106, 107, 99, 67, 195, 211, 147, 155, 219, 223, 159, 143, 135, 131, 139, 171,
    43, 35, 33, 1, 5, 21, 29, 61, 189, 191, 255, 127, 119, 87, 215, 151, 183, 182, 180, 244, 246, 242, 240, 176, 178, 162, 163, 161, 177, 49, 17, 16,
    0]

def tOf (L : List (Fin 8)) : Fin 256 → Fin 8 := fun i => L.getD i.val 0

def inv (t : Fin 256 → Fin 8) : ℕ := (Finset.univ.filter (fun i : Fin 256 => t i = t (i + 2))).card

theorem word_zero (t : Fin 256 → Fin 8) (b : Fin 8) : word t 0 b = false := by
  simp [word]

theorem word_succ (t : Fin 256 → Fin 8) (k : ℕ) (hk : k < 256) (b : Fin 8) :
    word t (k + 1) b = xor (word t k b) (decide (t ⟨k, hk⟩ = b)) := by
  unfold word
  by_cases h : t ⟨k, hk⟩ = b
  · have hf : Finset.univ.filter (fun i : Fin 256 => i.val < k + 1 ∧ t i = b)
        = insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hik : i.val = k
        · left; exact Fin.ext hik
        · right; exact ⟨by omega, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.lt_succ_self _, h⟩
        · exact ⟨by omega, h2⟩
    rw [hf, Finset.card_insert_of_notMem (by simp)]
    simp only [Nat.odd_add_one, h, decide_true, Bool.xor_true, decide_not]
  · have hf : Finset.univ.filter (fun i : Fin 256 => i.val < k + 1 ∧ t i = b)
        = Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hlt
        have hi : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
        exact h (hi ▸ h2)
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
    rw [hf]
    simp [h]

theorem word_eq (L : List (Fin 8)) (K : List ℕ) (h0 : K.getD 0 0 = 0)
    (hstep : ∀ k : Fin 256,
      K.getD (k.val + 1) 0 = K.getD k.val 0 ^^^ (1 <<< (L.getD k.val 0).val))
    (k : ℕ) (hk : k ≤ 256) (b : Fin 8) :
    word (tOf L) k b = (K.getD k 0).testBit b.val := by
  induction k with
  | zero => rw [h0, word_zero]; simp
  | succ k ih =>
    rw [word_succ _ k (by omega), ih (by omega), hstep ⟨k, by omega⟩, Nat.testBit_xor,
      Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [tOf, Fin.ext_iff]

theorem gray (L : List (Fin 8)) (K : List ℕ) (h0 : K.getD 0 0 = 0)
    (hstep : ∀ k : Fin 256,
      K.getD (k.val + 1) 0 = K.getD k.val 0 ^^^ (1 <<< (L.getD k.val 0).val))
    (hlt : ∀ k : Fin 256, K.getD k.val 0 < 256)
    (hinj : ∀ i j : Fin 256, K.getD i.val 0 = K.getD j.val 0 → i = j) :
    Function.Injective (fun k : Fin 256 => word (tOf L) k.val) := by
  intro i j hij
  apply hinj
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < 8
  · have := congrFun hij ⟨m, hm⟩
    simp only at this
    rw [word_eq L K h0 hstep i.val i.isLt.le, word_eq L K h0 hstep j.val j.isLt.le] at this
    exact this
  · have h256 : (256 : ℕ) ≤ 2 ^ m := by
      calc (256 : ℕ) = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt i) h256),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt j) h256)]

theorem inv_eq (t t' : Fin 256 → Fin 8) (h : Equivalent t t') : inv t' = inv t := by
  obtain ⟨σ, s, h | h⟩ := h
  · unfold inv
    refine Finset.card_bij (fun i _ => s + i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [h i, h (i + 2)] at hi
      have := σ.injective hi
      rw [this]
      congr 1
      abel
    · intro i _ j _ hij
      exact add_left_cancel hij
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨j - s, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h, h]
      have e1 : s + (j - s) = j := by abel
      have e2 : s + (j - s + 2) = j + 2 := by abel
      rw [e1, e2, hj]
  · unfold inv
    refine Finset.card_bij (fun i _ => s - i - 2) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [h i, h (i + 2)] at hi
      have := σ.injective hi
      have e1 : s - i - 2 + 2 = s - i := by abel
      have e2 : s - i - 2 = s - (i + 2) := by abel
      rw [e1, e2]
      exact this.symm
    · intro i _ j _ hij
      have : s - i - 2 = s - j - 2 := hij
      have h2 : i = s - 2 - (s - i - 2) := by abel
      rw [h2, this]
      abel
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨s - j - 2, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h, h]
      have e1 : s - (s - j - 2) = j + 2 := by abel
      have e2 : s - (s - j - 2 + 2) = j := by abel
      rw [e1, e2, hj]

theorem step1 : ∀ k : Fin 256,
    K1.getD (k.val + 1) 0 = K1.getD k.val 0 ^^^ (1 <<< (L1.getD k.val 0).val) := by decide +kernel

theorem step2 : ∀ k : Fin 256,
    K2.getD (k.val + 1) 0 = K2.getD k.val 0 ^^^ (1 <<< (L2.getD k.val 0).val) := by decide +kernel

theorem lt1 : ∀ k : Fin 256, K1.getD k.val 0 < 256 := by decide +kernel

theorem lt2 : ∀ k : Fin 256, K2.getD k.val 0 < 256 := by decide +kernel

theorem inj1 : ∀ i j : Fin 256, K1.getD i.val 0 = K1.getD j.val 0 → i = j := by decide +kernel

theorem inj2 : ∀ i j : Fin 256, K2.getD i.val 0 = K2.getD j.val 0 → i = j := by decide +kernel

theorem bal1 : ∀ b : Fin 8, (Finset.univ.filter (fun i : Fin 256 => tOf L1 i = b)).card = 32 := by
  decide +kernel

theorem bal2 : ∀ b : Fin 8, (Finset.univ.filter (fun i : Fin 256 => tOf L2 i = b)).card = 32 := by
  decide +kernel

theorem inv1 : inv (tOf L1) = 37 := by decide +kernel

theorem inv2 : inv (tOf L2) = 33 := by decide +kernel

end OMA.S_mo_361217.Proof

open OMA.S_mo_361217 OMA.S_mo_361217.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361217.main) := by
  intro h
  have he := h (tOf L1) (tOf L2) ⟨gray L1 K1 rfl step1 lt1 inj1, bal1⟩
    ⟨gray L2 K2 rfl step2 lt2 inj2, bal2⟩
  have := inv_eq _ _ he
  rw [inv1, inv2] at this
  exact absurd this (by decide)

import json
res=json.load(open('/tmp/claude-0/s3/fp/gen/gray_0.json'))
(s1,inv1,t1,p1)=[r for r in res if r[0]==0][0]
(s2,inv2,t2,p2)=[r for r in res if r[0]==1][0]
assert inv1!=inv2
def lst(xs,per=32):
    rows=[', '.join(map(str,xs[i:i+per])) for i in range(0,len(xs),per)]
    return '[' + ',\n    '.join(rows) + ']'
out=f'''import OMAStatements.S_mo_361217
import Mathlib

namespace OMA.S_mo_361217.Proof

open OMA.S_mo_361217

def L1 : List (Fin 8) :=
  {lst(t1)}

def K1 : List ℕ :=
  {lst(p1+[0])}

def L2 : List (Fin 8) :=
  {lst(t2)}

def K2 : List ℕ :=
  {lst(p2+[0])}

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

theorem inv1 : inv (tOf L1) = {inv1} := by decide +kernel

theorem inv2 : inv (tOf L2) = {inv2} := by decide +kernel

end OMA.S_mo_361217.Proof

open OMA.S_mo_361217 OMA.S_mo_361217.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361217.main) := by
  intro h
  have he := h (tOf L1) (tOf L2) ⟨gray L1 K1 rfl step1 lt1 inj1, bal1⟩
    ⟨gray L2 K2 rfl step2 lt2 inj2, bal2⟩
  have := inv_eq _ _ he
  rw [inv1, inv2] at this
  exact absurd this (by decide)
'''
open('/tmp/claude-0/s3/fp/mo-361217.lean','w').write(out)

from fractions import Fraction as F
from math import comb
import sys
sys.path.insert(0,'.')
from functools import lru_cache
@lru_cache(None)
def eul(n,k):
    if n==0: return 1 if k==0 else 0
    if k==0: return eul(n-1,0)
    return (k+1)*eul(n-1,k)+max(n-1-(k-1),0)*eul(n-1,k-1)
B=[]
for n in range(31):
    B.append(1-sum(F(comb(n,k),n-k+1)*B[k] for k in range(n)))
def q(x):
    if x.denominator==1: return str(x.numerator) if x>=0 else f"({x.numerator})"
    return f"({x.numerator}/{x.denominator})"
E="[\n"+",\n".join("  ["+", ".join(str(eul(n,k)) for k in range(n+1))+"]" for n in range(31))+"]"
BL="["+", ".join(q(b) for b in B)+"]"
src=f'''import OMAStatements.S_mo_447278
import Mathlib

namespace OMA.S_mo_447278.Proof

open OMA.S_mo_447278

def step (n : ℕ) (r : List ℕ) : List ℕ :=
  (List.range (n + 2)).map (fun j => match j with
    | 0 => r.getD 0 0
    | k + 1 => (k + 2) * r.getD (k + 1) 0 + (n - k) * r.getD k 0)

def row : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => step n (row n)

theorem row_length (n : ℕ) : (row n).length = n + 1 := by
  cases n <;> simp [row, step]

theorem eul_row : ∀ n k, eulerian n k = (row n).getD k 0
  | 0, 0 => by simp [eulerian, row]
  | 0, k + 1 => by simp [eulerian, row]
  | n + 1, 0 => by
    rw [eulerian, eul_row n 0]
    simp [row, step]
  | n + 1, k + 1 => by
    rw [eulerian, eul_row n (k + 1), eul_row n k]
    by_cases h : k < n + 1
    · simp [row, step, h]
    · have h1 : (row n).getD (k + 1) 0 = 0 := by
        rw [List.getD_eq_default]
        rw [row_length]
        omega
      have h2 : n - k = 0 := by omega
      have h3 : (row (n + 1)).getD (k + 1) 0 = 0 := by
        rw [List.getD_eq_default]
        rw [row_length]
        omega
      rw [h1, h2, h3]
      simp

def E : List (List ℕ) := {E}

theorem E_ok : E.getD 0 [] = [1] ∧ ∀ n < 30, E.getD (n + 1) [] = step n (E.getD n []) := by
  decide +kernel

theorem row_E : ∀ n, n ≤ 30 → row n = E.getD n []
  | 0, _ => E_ok.1.symm
  | n + 1, h => by
    rw [row, row_E n (by omega), E_ok.2 n (by omega)]

def ch (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n - k).factorial)

theorem ch_eq (n k : ℕ) (h : k ≤ n) : n.choose k = ch n k :=
  Nat.choose_eq_factorial_div_factorial h

def bracket' (n k : ℕ) : ℕ := ((Finset.range (n + 1)).lcm fun j => ch n j) / ch n k

theorem brk (n k : ℕ) (h : k ≤ n) : bracket n k = bracket' n k := by
  unfold bracket bracket'
  rw [ch_eq n k h]
  congr 1
  apply Finset.lcm_congr rfl
  intro j hj
  exact ch_eq n j (by have := Finset.mem_range.1 hj; omega)

def BL : List ℚ := {BL}

theorem BL_ok : ∀ n < 31, BL.getD n 0 =
    1 - ∑ k ∈ Finset.range n, (ch n k : ℚ) / ((n : ℚ) - (k : ℚ) + 1) * BL.getD k 0 := by
  decide +kernel

theorem bern : ∀ n, n < 31 → bernoulli' n = BL.getD n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [bernoulli'_def, BL_ok n hn]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [ih k hk' (by omega), ch_eq n k (by omega)]

theorem key : ∀ n < 31, BL.getD n 0 =
    ((∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * ((bracket' n k * (E.getD n []).getD k 0 : ℕ) : ℤ) : ℤ) : ℚ) /
      (((Finset.range (n + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  decide +kernel

end OMA.S_mo_447278.Proof

open OMA.S_mo_447278 OMA.S_mo_447278.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_447278.main := by
  intro n hn
  have hn' : n < 31 := by omega
  rw [bern n hn', key n hn']
  have hs : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * ((bracket' n k * (E.getD n []).getD k 0 : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (T n k : ℤ) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [T, brk n k (by omega), eul_row, row_E n hn]
  rw [hs]
'''
open('../mo-447278.lean','w').write(src)

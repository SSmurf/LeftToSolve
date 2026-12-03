import itertools
def vec(d):
    return "![" + ", ".join(d.get(i,"0") for i in range(4)) + "]"
cases=[]
# by_cases order: h0 (n 0 = 0) first branch = zero. product order: for each index, first branch zero(True), second nonzero
for pat in itertools.product([True,False],repeat=4):   # True = zero
    Z=[i for i in range(4) if not pat[i]]
    others=[i for i in range(4) if pat[i]]
    hs=", ".join(f"h{i}" for i in range(4))
    if len(Z)==0:
        cases.append(f"  · exact hn0 (by ext i; fin_cases i <;> simp [*])")
        continue
    if len(Z)==1:
        a=Z[0]; b=others[0]
        x={a:f"2 * n {a}", b:"1"}; y={a:f"n {a}", b:"1"}
    elif len(Z)==2:
        a,b=Z; c=others[0]
        x={a:f"n {a}", c:"1"}; y={b:f"-n {b}", c:"1"}
    elif len(Z)==3:
        a,b,c=Z
        x={a:f"n {a}", c:f"2 * n {c}"}; y={b:f"-n {b}", c:f"n {c}"}
    else:
        x={0:"n 0",1:"n 1"}; y={2:"-n 2",3:"-n 3"}
    tail = "\n      ring" if len(Z) in (1,3) else ""
    cases.append(f"  · refine key {vec(x)} {vec(y)} ?_ ?_ ?_\n    · rw [sparse_iff]; simp [*]\n    · rw [sparse_iff]; simp [*]\n    · ext i\n      fin_cases i <;> simp [*]"+tail)
norec="\n".join(cases)
# partition cases
pc=[]
for pat in itertools.product([True,False],repeat=4):
    Z=[i for i in range(4) if not pat[i]]
    hs=", ".join(f"h{i}" for i in range(4))
    if len(Z)!=2:
        pc.append(f"  · rw [sparse_iff] at hx; simp [*] at hx")
        continue
    a,b=Z
    if a==0: w=(0,b)
    elif a==1: w=(1,b)
    else: w=(2,3)
    pc.append(f"  · fin_cases c\n    · refine ⟨{w[0]}, by simp [dec, A0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, *], ?_⟩\n      intro j hj; fin_cases j <;> simp_all [dec, A0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]\n    · refine ⟨{w[1]}, by simp [dec, A0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, *], ?_⟩\n      intro j hj; fin_cases j <;> simp_all [dec, A0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]")
part="\n".join(pc)
out=f'''import OMAStatements.S_mo_363869
import Mathlib

namespace OMA.S_mo_363869.Proof

lemma sparse_iff (v : Fin 4 → ℝ) : ExactlySparse 2 v ↔
    (if v 0 = 0 then 0 else 1) + (if v 1 = 0 then 0 else 1) + (if v 2 = 0 then 0 else 1) +
      (if v 3 = 0 then 0 else 1) = 2 := by
  classical
  have h : (Function.support v).ncard = (Finset.univ.filter fun i => v i ≠ 0).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  rw [ExactlySparse, h, Finset.card_filter, Fin.sum_univ_four]
  simp only [ne_eq, ite_not]

theorem norec (r : ℕ) (hr : r ≤ 2) (B : Matrix (Fin r) (Fin 4) ℝ) : ¬ AllowsRecovery 2 B := by
  intro hinj
  obtain ⟨n, hBn, hn0⟩ : ∃ n : Fin 4 → ℝ, B.mulVec n = 0 ∧ n ≠ 0 := by
    have hni : ¬ Function.Injective B.mulVecLin := fun hi => by
      have h1 := LinearMap.finrank_le_finrank_of_injective hi
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
      omega
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hni
    push Not at hni
    obtain ⟨n, hn, hn0⟩ := hni
    exact ⟨n, by simpa using hn, hn0⟩
  have key : ∀ x x' : Fin 4 → ℝ, ExactlySparse 2 x → ExactlySparse 2 x' → x - x' = n → False := by
    intro x x' hx hx' hd
    have h1 : B.mulVec x = B.mulVec x' := by
      have h2 := congrArg B.mulVec hd
      rw [Matrix.mulVec_sub, hBn] at h2
      exact sub_eq_zero.1 h2
    have h3 : x = x' := hinj hx hx' h1
    apply hn0
    rw [← hd, h3, sub_self]
  by_cases h0 : n 0 = 0 <;> by_cases h1 : n 1 = 0 <;> by_cases h2 : n 2 = 0 <;>
    by_cases h3 : n 3 = 0
{norec}

def A0 : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0]

open scoped Classical in
noncomputable def dec (y : Fin 2 → ℝ) (i : Fin 4) : Fin 2 :=
  if y 0 ≠ 0 then (if i = 0 then 0 else 1)
  else if y 1 ≠ 0 then (if i = 1 then 0 else 1)
  else (if i = 2 then 0 else 1)

theorem part : AllowsPartition 2 A0 := by
  refine ⟨dec, ?_⟩
  intro x hx c
  by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;> by_cases h2 : x 2 = 0 <;>
    by_cases h3 : x 3 = 0
{part}

end OMA.S_mo_363869.Proof

open OMA.S_mo_363869.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_363869.main :=
  ⟨2, 4, 2, le_refl 2, by norm_num, by norm_num, ⟨A0, part⟩, fun r hr B => norec r hr B⟩
'''
open('/tmp/claude-0/s3/fp/mo-363869.lean','w').write(out)

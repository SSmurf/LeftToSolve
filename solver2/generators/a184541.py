import sys; sys.path.insert(0,'/home/user/work/tm')
from tm import TM, lit
S=16
def bit(d,j): return (d>>j)&1
def rw(x,j): return 4*bit(x,j)+2*bit(x,j+1)+bit(x,j+2)
def col(u,v,w,j): return 4*bit(u,j)+2*bit(v,j)+bit(w,j)
def tri(u,v,w):
    return rw(u,0)<=rw(v,0)<=rw(w,0) and rw(u,1)<=rw(v,1)<=rw(w,1) and col(u,v,w,0)<=col(u,v,w,1)<=col(u,v,w,2)<=col(u,v,w,3)
NT=7
T=[[1]*(S*S)]
for k in range(NT):
    T.append([sum(T[k][d1*S+d2] for d2 in range(S) if tri(d0,d1,d2)) for d0 in range(S) for d1 in range(S)])
A=[sum(t) for t in T]
q=[1,-5,10,-10,5,-1]; r=5; J0=2
for d in range(S*S): assert sum(q[k]*T[J0+r-k][d] for k in range(r+1))==0
assert sum(q[k]*A[1+r-k] for k in range(r+1))==0
def B(x,j): return f"{x} % 2" if j==0 else f"{x} / {2**j} % 2"
def RW(x,j): return f"4 * ({B(x,j)}) + 2 * ({B(x,j+1)}) + {B(x,j+2)}"
def COL(u,v,w,j): return f"4 * ({B(u,j)}) + 2 * ({B(v,j)}) + {B(w,j)}"
def ARITH(u,v,w):
    cs=[]
    for j in range(2):
        cs.append(f"{RW(u,j)} ≤ {RW(v,j)}"); cs.append(f"{RW(v,j)} ≤ {RW(w,j)}")
    for j in range(3): cs.append(f"{COL(u,v,w,j)} ≤ {COL(u,v,w,j+1)}")
    return '('+' ∧ '.join(cs)+')'
def L(k): return '(['+', '.join(map(str,T[k]))+'] : List ℤ)'
CT="Fin (2 ^ 4)"; AL="Fin 4 → Fin 2"
def sym(d): return f"(finFunctionFinEquiv.symm {d} : {AL})"
g=TM.__new__(TM); g.sid='oeis-a184541'; g.q=q; g.r=r; g.shift=1; g.A=A[1:]
o=g.header('PowerSeries'); w=o.append
o[1]=o[1]+'\nset_option synthInstance.maxHeartbeats 2000000 in\nset_option synthInstance.maxSize 100000 in'
ar=ARITH('d0.val','d1.val','d2.val')
w(f"  have hR : ∀ d0 d1 d2 : {CT}, TriOK {sym('d0')} {sym('d1')} {sym('d2')} ↔ {ar} := by\n    unfold TriOK Lex3\n    decide +kernel")
w(f"  have h0 : ∀ d0 d1 : {CT}, (1 : ℤ) = {L(0)}.getD (d0.val * 16 + d1.val) 0 := by\n    decide +kernel")
for k in range(NT):
    w(f"  have hs{k} : ∀ d0 d1 : {CT}, (∑ d2 : {CT}, (if {ar} then (1 : ℤ) else 0) * {L(k)}.getD (d1.val * 16 + d2.val) 0) = {L(k+1)}.getD (d0.val * 16 + d1.val) 0 := by\n    decide +kernel")
w(f"  have hbase : ∀ d0 d1 : {CT}, "+' + '.join(f"{lit(q[k])} * {L(J0+r-k)}.getD (d0.val * 16 + d1.val) 0" for k in range(r+1))+" = 0 := by\n    decide +kernel")
for k in range(1,NT+1):
    w(f"  have hsum{k} : (∑ p : {CT} × {CT}, {L(k)}.getD (p.1.val * 16 + p.2.val) 0) = {A[k]} := by\n    decide +kernel")
w(open('/home/user/work/tm/partA4.lean').read().rstrip('\n'))
w(f"  have hT0 : ∀ d0 d1 : {CT}, c 0 {sym('d0')} {sym('d1')} = {L(0)}.getD (d0.val * 16 + d1.val) 0 := by\n    intro d0 d1\n    rw [L2]\n    exact h0 d0 d1")
for k in range(NT):
    w(f"  have hT{k+1} : ∀ d0 d1 : {CT}, c {k+1} {sym('d0')} {sym('d1')} = {L(k+1)}.getD (d0.val * 16 + d1.val) 0 := by\n    intro d0 d1\n    rw [show c {k+1} = c ({k} + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]\n    simp only [hR, hT{k}]\n    exact hs{k} d0 d1")
def rec(fn): return ' + '.join(f"{lit(q[k])} * {fn(r-k)}" for k in range(r+1))
w(f"  have hrec : ∀ (n : ℕ) (u v : {AL}), "+rec(lambda j: f"c (n + {j+J0}) u v")+" = 0 := by")
w("    intro n\n    induction n with")
w("    | zero =>\n      intro u v\n      rw [← finFunctionFinEquiv.symm_apply_apply u, ← finFunctionFinEquiv.symm_apply_apply v]")
w("      simp only [Nat.zero_add, "+', '.join(f"hT{k}" for k in range(J0,J0+r+1))+"]")
w("      exact hbase _ _")
w("    | succ n ih =>\n      intro u v")
w("      show "+rec(lambda j: f"c (n + {j+J0} + 1) u v")+" = 0")
w("      rw ["+', '.join(f"L3 (n + {j+J0}) u v" for j in range(r,-1,-1))+"]")
w("      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]")
w("      refine Finset.sum_eq_zero (fun w _ => ?_)")
w("      have := ih v w")
w("      generalize (if TriOK u v w then (1 : ℤ) else 0) = m")
w("      linear_combination m * this")
w("  have hA7 : ∀ n : ℕ, "+rec(lambda j: f"(a (n + {j+J0}) : ℤ)")+" = 0 := by")
w("    intro n")
w("    rw ["+', '.join(f"L1 (n + {j+J0})" for j in range(r,-1,-1))+"]")
w("    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]")
w("    exact Finset.sum_eq_zero (fun p _ => hrec n p.1 p.2)")
for k in range(1,NT+1):
    w(f"  have ha{k} : (a {k} : ℤ) = {A[k]} := by\n    rw [L1, ← Equiv.sum_comp ((finFunctionFinEquiv.symm : {CT} ≃ ({AL})).prodCongr (finFunctionFinEquiv.symm : {CT} ≃ ({AL})))]\n    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hT{k}]\n    exact hsum{k}")
w("  clear "+' '.join([f"hs{k}" for k in range(NT)]+[f"hsum{k}" for k in range(1,NT+1)]+[f"hT{k}" for k in range(NT+1)]+["hbase","h0","hR","hrec","L1","L2","L3","Lcons","hc"]))
w("  have hA : ∀ n : ℕ, "+rec(lambda j: f"(a (n + {j} + 1) : ℤ)")+" = 0 := by")
w("    intro n\n    cases n with")
w("    | zero =>\n      simp only [Nat.zero_add, Nat.reduceAdd]\n      rw [ha1, ha2, ha3, ha4, ha5, ha6]\n      norm_num")
w("    | succ m =>\n      have := hA7 m\n      simp only [Nat.add_assoc, Nat.reduceAdd] at this ⊢\n      exact this")
o+=g.gf([0,89,-252,265,-123,22])
def P(x): return f"(1 / 24) * ({x} : ℚ) ^ 4 + (3 / 4) * ({x} : ℚ) ^ 3 + (383 / 24) * ({x} : ℚ) ^ 2 + (201 / 4) * ({x} : ℚ) + 22"
w("  have hcl : ∀ n : ℕ, "+' ∧\n      '.join(f"(a (n + {j}) : ℚ) = {P(f'((n + {j} : ℕ) : ℚ)')}" for j in range(1,6))+" := by")
w("    intro n\n    induction n with")
w("    | zero =>")
for k in range(1,6): w(f"      have q{k} : (a {k} : ℚ) = {A[k]} := by exact_mod_cast ha{k}")
w("      simp only [Nat.zero_add]\n      rw [q1, q2, q3, q4, q5]\n      norm_num")
w("    | succ n ih =>\n      obtain ⟨h1, h2, h3, h4, h5⟩ := ih\n      have e := hA n\n      simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at e ⊢")
w("      refine ⟨h2, h3, h4, h5, ?_⟩")
w("      have eq : "+' + '.join(f"{lit(q[k],'ℚ')} * (a (n + {r-k+1}) : ℚ)" for k in range(r+1))+" = 0 := by exact_mod_cast e")
w("      push_cast at h1 h2 h3 h4 h5 ⊢")
w("      linear_combination eq + 5 * h5 - 10 * h4 + 10 * h3 - 5 * h2 + h1")
w("  have hQ0 : constantCoeff ((1 - X) ^ 5 : ℚ⟦X⟧) ≠ 0 := by simp")
w("  refine ⟨?_, ?_, ?_⟩")
w("  · intro n hn\n    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩\n    have := hA m")
w("    rw [show m + 6 - 1 = m + 5 from rfl, show m + 6 - 2 = m + 4 from rfl, show m + 6 - 3 = m + 3 from rfl, show m + 6 - 4 = m + 2 from rfl, show m + 6 - 5 = m + 1 from rfl]")
w("    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at this\n    linear_combination this")
w("  · unfold G\n    rw [← hf, PowerSeries.eq_mul_inv_iff_mul_eq hQ0]\n    linear_combination key")
w("  · intro n hn\n    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩\n    exact (hcl m).1")
open('/home/user/open-math-agents/proofs/oeis-a184541.lean','w').write('\n'.join(o)+'\n')

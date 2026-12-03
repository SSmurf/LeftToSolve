import sys, itertools; sys.path.insert(0,'/home/user/work/tm')
from tm import TM, lit
from math import comb
S=14
def bitv(k,c): return (k%2+min(c,k//2))%2
rows=[tuple(bitv(k,c) for c in range(7)) for k in range(S)]
def av(a,b,c): return (a,b,c)!=(0,0,1) and (a,b,c)!=(1,1,0)
valid=[r for r in itertools.product([0,1],repeat=7) if all(av(r[c],r[c+1],r[c+2]) for c in range(5))]
assert sorted(valid)==sorted(rows) and len(set(rows))==14
def tri(u,v,w): return all(av(rows[u][c],rows[v][c],rows[w][c]) for c in range(7))
NT=8
T=[[1]*(S*S)]
for k in range(NT):
    T.append([sum(T[k][d1*S+d2] for d2 in range(S) if tri(d0,d1,d2)) for d0 in range(S) for d1 in range(S)])
A=[sum(t) for t in T]
r=8; q=[(-1)**k*comb(8,k) for k in range(9)]
for d in range(S*S): assert sum(q[k]*T[r-k][d] for k in range(r+1))==0
def B(x,c): return f"{x} % 2" if c==0 else f"({x} % 2 + min {c} ({x} / 2)) % 2"
def ARITH(u,v,w): return '('+' ∧ '.join(f"({B(u,c)} = {B(v,c)} → {B(v,c)} = {B(w,c)})" for c in range(7))+')'
for u in range(S):
    for v in range(S):
        for w in range(S):
            assert tri(u,v,w)==all((bitv(u,c)!=bitv(v,c)) or bitv(v,c)==bitv(w,c) for c in range(7))
def L(k): return '(['+', '.join(map(str,T[k]))+'] : List ℤ)'
CT="Fin 14"
ROW="(fun (k : Fin 14) (c : Fin 7) => if (k.val % 2 + min c.val (k.val / 2)) % 2 = 0 then (0 : Fin 2) else 1)"
g=TM.__new__(TM); g.sid='oeis-a202049'; g.q=q; g.r=r; g.shift=1; g.A=A[1:]
o=g.header('PowerSeries'); w=o.append
ar=ARITH('d0.val','d1.val','d2.val')
w("  obtain ⟨row, hrow, hsurj, hinj, hTR⟩ : ∃ row : Fin 14 → Fin 7 → Fin 2,")
w("      (∀ k : Fin 14, ∀ c : Fin 5, avoids3 (row k ⟨c.1, by omega⟩) (row k ⟨c.1 + 1, by omega⟩) (row k ⟨c.1 + 2, by omega⟩)) ∧")
w("      (∀ r : Fin 7 → Fin 2, (∀ c : Fin 5, avoids3 (r ⟨c.1, by omega⟩) (r ⟨c.1 + 1, by omega⟩) (r ⟨c.1 + 2, by omega⟩)) → ∃ k : Fin 14, r = row k) ∧")
w("      (∀ k k' : Fin 14, row k = row k' → k = k') ∧")
w(f"      (∀ d0 d1 d2 : Fin 14, (∀ c : Fin 7, avoids3 (row d0 c) (row d1 c) (row d2 c)) ↔ {ar}) := by")
w(f"    refine ⟨{ROW}, ?_, ?_, ?_, ?_⟩")
w("    · unfold avoids3\n      decide +kernel")
w("    · unfold avoids3\n      decide +kernel")
w("    · decide +kernel")
w("    · unfold avoids3\n      decide +kernel")
w(f"  have h0 : ∀ d0 d1 : {CT}, (1 : ℤ) = {L(0)}.getD (d0.val * 14 + d1.val) 0 := by\n    decide +kernel")
for k in range(NT):
    w(f"  have hs{k} : ∀ d0 d1 : {CT}, (∑ d2 : {CT}, (if {ar} then (1 : ℤ) else 0) * {L(k)}.getD (d1.val * 14 + d2.val) 0) = {L(k+1)}.getD (d0.val * 14 + d1.val) 0 := by\n    decide +kernel")
w(f"  have hbase : ∀ d0 d1 : {CT}, "+' + '.join(f"{lit(q[k])} * {L(r-k)}.getD (d0.val * 14 + d1.val) 0" for k in range(r+1))+" = 0 := by\n    decide +kernel")
for k in range(1,NT+1):
    w(f"  have hsum{k} : (∑ p : {CT} × {CT}, {L(k)}.getD (p.1.val * 14 + p.2.val) 0) = {A[k]} := by\n    decide +kernel")
w(open('/home/user/work/a202049/partA.lean').read().rstrip('\n').replace('ARITH',ar))
w(f"  have hT0 : ∀ d0 d1 : {CT}, c 0 d0 d1 = {L(0)}.getD (d0.val * 14 + d1.val) 0 := by\n    intro d0 d1\n    rw [L2]\n    exact h0 d0 d1")
for k in range(NT):
    w(f"  have hT{k+1} : ∀ d0 d1 : {CT}, c {k+1} d0 d1 = {L(k+1)}.getD (d0.val * 14 + d1.val) 0 := by\n    intro d0 d1\n    rw [show c {k+1} = c ({k} + 1) from rfl, L3]\n    simp only [hR, hT{k}]\n    exact hs{k} d0 d1")
def rec(fn): return ' + '.join(f"{lit(q[k])} * {fn(r-k)}" for k in range(r+1))
w(f"  have hrec : ∀ (n : ℕ) (u v : {CT}), "+rec(lambda j: f"c (n + {j}) u v")+" = 0 := by")
w("    intro n\n    induction n with")
w("    | zero =>\n      intro u v")
w("      simp only [Nat.zero_add, "+', '.join(f"hT{k}" for k in range(r+1))+"]")
w("      exact hbase _ _")
w("    | succ n ih =>\n      intro u v")
w("      show "+rec(lambda j: f"c (n + {j} + 1) u v")+" = 0")
w("      rw ["+', '.join(f"L3 (n + {j}) u v" for j in range(r,-1,-1))+"]")
w("      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]")
w("      refine Finset.sum_eq_zero (fun w _ => ?_)")
w("      have := ih v w")
w("      generalize (if TriOK u v w then (1 : ℤ) else 0) = m")
w("      linear_combination m * this")
w("  have hA : ∀ n : ℕ, "+rec(lambda j: f"(a (n + {j} + 1) : ℤ)")+" = 0 := by")
w("    intro n")
w("    rw ["+', '.join(f"L1 (n + {j})" for j in range(r,-1,-1))+"]")
w("    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]")
w("    exact Finset.sum_eq_zero (fun p _ => hrec (n + 1) p.1 p.2)")
for k in range(1,NT+1):
    w(f"  have ha{k} : (a {k} : ℤ) = {A[k]} := by\n    rw [show a {k} = a ({k-1} + 1) from rfl, L1]\n    simp only [Nat.reduceAdd, hT{k}]\n    exact hsum{k}")
w("  have ha0 : a 0 = 0 := by\n    unfold a\n    simp")
w("  clear "+' '.join([f"hs{k}" for k in range(NT)]+[f"hsum{k}" for k in range(1,NT+1)]+[f"hT{k}" for k in range(NT+1)]+["hbase","h0","hR","hTR","hrec","L1","L2","L3","Lcons","hc","hcard","hrow","hsurj","hinj","hGood","hTri"]))
num=[0]+[14*c for c in [69,-316,699,-918,755,-384,111,-14]]
o+=g.gf(num)
w("  have hfa : (fun n : ℕ => (a n : ℚ)) = f := by\n    rw [hf]\n    funext n\n    split_ifs with h\n    · rw [h, ha0]\n      simp\n    · rfl")
w("  refine ⟨?_, ?_⟩")
w("  · rw [hfa]\n    linear_combination key")
w("  · intro n hn\n    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩\n    have := hA m")
w("    rw ["+', '.join(f"show m + 9 - {i} = m + {9-i} from rfl" for i in range(1,9))+"]")
w("    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at this\n    linear_combination this")
open('/home/user/open-math-agents/proofs/oeis-a202049.lean','w').write('\n'.join(o)+'\n')

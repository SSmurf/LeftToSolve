import mpmath as mp
from sympy import symbols, Poly, cyclotomic_poly, jacobi_symbol, gcd, isprime, factorint, expand, ZZ
mp.mp.dps = 80
x = symbols('x')
ns=[3,5,7,11,13,15,17,19,21,23,29,31,33,35]
def polymul(a,b):
    r=[mp.mpc(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            r[i+j]+=u*v
    return r
def lean(coeffs):  # low->high ints
    ts=[]
    for k,c in enumerate(coeffs):
        if c==0: continue
        mon = "1" if k==0 else ("X" if k==1 else f"X ^ {k}")
        a=abs(c)
        if k==0: t=f"{a}"
        elif a==1: t=mon
        else: t=f"{a} * {mon}"
        ts.append(("- " if c<0 else "+ ")+t)
    if not ts: return "0"
    s=" ".join(ts)
    if s.startswith("+ "): s=s[2:]
    elif s.startswith("- "): s="-"+s[2:]
    return "("+s+" : Polynomial ℤ)"
out=["import OMAStatements.S_mo_131833","import Mathlib","","namespace OMA.Aux131833","open Polynomial",""]
for n in ns:
    sgn = 1 if n%4==1 else -1
    d = sgn*n
    z = mp.e**(2j*mp.pi/n)
    F=[mp.mpc(1)];G=[mp.mpc(1)]
    for k in range(1,n):
        if gcd(k,n)!=1: continue
        if jacobi_symbol(k,n)==1: F=polymul(F,[-z**k,1])
        else: G=polymul(G,[-z**k,1])
    sq = mp.sqrt(mp.mpc(d))
    A=[u+v for u,v in zip(F,G)]; B=[(u-v)/sq for u,v in zip(F,G)]
    Ai=[int(mp.nint(c.real)) for c in A]; Bi=[int(mp.nint(c.real)) for c in B]
    assert all(abs(c-a)<1e-30 for c,a in zip(A,Ai)) and all(abs(c-b)<1e-30 for c,b in zip(B,Bi)), n
    PA=Poly(sum(c*x**k for k,c in enumerate(Ai)),x); PB=Poly(sum(c*x**k for k,c in enumerate(Bi)),x)
    cyc=Poly(cyclotomic_poly(n,x),x)
    assert (4*cyc - (PA*PA - d*PB*PB)).is_zero, n
    stmt=f"∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic {n} ℤ = A ^ 2 - (-1) ^ (({n} - 1) / 2) * (({n} : ℕ) : Polynomial ℤ) * B ^ 2"
    out.append(f"theorem L{n} : {stmt} := by")
    out.append(f"  refine ⟨{lean(Ai)}, {lean(Bi)}, ?_⟩")
    out.append(f"  have e : ((-1 : Polynomial ℤ) ^ (({n} - 1) / 2)) = {'1' if sgn==1 else '-1'} := by norm_num")
    if isprime(n):
        out.append(f"  haveI : Fact (Nat.Prime {n}) := ⟨by norm_num⟩")
        out.append(f"  rw [Polynomial.cyclotomic_prime ℤ {n}, e]")
        out.append("  simp only [Finset.sum_range_succ, Finset.sum_range_zero]")
        out.append("  push_cast")
        out.append("  ring")
    else:
        q,p=sorted(factorint(n).keys())
        cl=[int(c) for c in reversed(cyc.all_coeffs())]
        phiq="("+" + ".join(["1","X"]+[f"X ^ {i}" for i in range(2,q)])+" : Polynomial ℤ)"
        ex="("+" + ".join(["1"]+[f"X ^ {p*i}" for i in range(1,q)])+" : Polynomial ℤ)"
        out.append(f"  have h3 : Polynomial.cyclotomic {q} ℤ = {phiq} := by")
        out.append(f"    haveI : Fact (Nat.Prime {q}) := ⟨by norm_num⟩")
        out.append(f"    rw [Polynomial.cyclotomic_prime ℤ {q}]")
        out.append("    simp only [Finset.sum_range_succ, Finset.sum_range_zero]")
        out.append("    ring")
        out.append(f"  have hne : {phiq} ≠ 0 := by rw [← h3]; exact Polynomial.cyclotomic_ne_zero {q} ℤ")
        out.append(f"  have h' : Polynomial.cyclotomic {n} ℤ * {phiq} = {ex} := by")
        out.append(f"    rw [← h3, show ({n} : ℕ) = {q} * {p} from rfl,")
        out.append(f"      ← Polynomial.cyclotomic_expand_eq_cyclotomic_mul (by norm_num) (by norm_num) ℤ, h3]")
        out.append("    simp only [map_add, map_one, map_pow, Polynomial.expand_X]")
        out.append("    ring")
        out.append(f"  have hc : Polynomial.cyclotomic {n} ℤ = {lean(cl)} := by")
        out.append("    apply mul_right_cancel₀ hne")
        out.append("    rw [h']")
        out.append("    ring")
        out.append("  rw [hc, e]")
        out.append("  push_cast")
        out.append("  ring")
    out.append("")
out+=["theorem nsq9 : ¬ Squarefree 9 := fun h => absurd (Nat.isUnit_iff.1 (h 3 ⟨1, by norm_num⟩)) (by norm_num)",
"theorem nsq25 : ¬ Squarefree 25 := fun h => absurd (Nat.isUnit_iff.1 (h 5 ⟨1, by norm_num⟩)) (by norm_num)",
"theorem nsq27 : ¬ Squarefree 27 := fun h => absurd (Nat.isUnit_iff.1 (h 3 ⟨3, by norm_num⟩)) (by norm_num)",
"","end OMA.Aux131833","","open OMA.Aux131833 in",
"theorem OMA.solution : type_of% @OMA.S_mo_131833.main := by",
"  intro n hn hodd hsq",
"  rw [Finset.mem_Icc] at hn",
"  obtain ⟨h1, h2⟩ := hn",
"  interval_cases n",
"  all_goals first | (exfalso; revert hodd; decide) | exact absurd hsq nsq9 | exact absurd hsq nsq25 | exact absurd hsq nsq27 | "+" | ".join(f"exact L{n}" for n in ns),""]
open('../w/mo-131833.lean','w').write("\n".join(out))

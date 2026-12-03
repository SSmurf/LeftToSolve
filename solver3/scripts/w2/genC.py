import sympy as sp, sys, pickle
from gen import lean, wrap, X, v, W, P, u, m, n
which=sys.argv[1]
d=pickle.load(open('cert%s.pkl'%which,'rb'))
b,l,cW,deg,K,R=d['b'],d['l'],d['cW'],d['deg'],d['K'],d['R']
Bn=['B']+['B%d'%j for j in range(1,deg+1)]
c=[sp.expand(sum(l[i][j]*b[j] for j in range(deg+1))) for i in range(K+1)]
RX=sp.Poly(R,X) if R!=0 else None
r={}
if RX is not None:
    for (kk,),cc in RX.terms():
        assert kk%2==0; r[kk//2]=sp.Integer(cc)
Rv=sp.expand(sum(cc*v**(2*i)*P**(2*K-2*i) for i,cc in r.items()))
assert sp.expand(sum(v**(2*i)*P**(2*K-2*i)*c[i] for i in range(K+1))-Rv-cW*(W*u-1))==0
vars_=(W,v)
def L(e): return lean(e,vars_).strip()
def Wp(s,ind): return wrap(s,ind)
PL='(1 + v ^ 2 + v ^ 4)'
UL='(1 - v ^ 2 - 3 * v ^ 4)'
if which=='184':
    pn=['33 * N * (3 * N - 1) * (3 * N - 2)','11 * (2047 * N ^ 3 - 10725 * N ^ 2 + 17192 * N - 8520)','9 * (-4397 * N ^ 3 - 10169 * N ^ 2 + 110500 * N - 145368)','-(54 * (2 * N - 5) * (5353 * N ^ 2 - 33313 * N + 53904))','-(115668 * (2 * N - 5) * (2 * N - 7) * (N - 4))']
else:
    pn=['12 * N * (1573 * N - 2085) * (3 * N - 1) * (3 * N + 1)','(259519 * N ^ 4 - 6550685 * N ^ 3 + 19840883 * N ^ 2 - 20466403 * N + 6720078)','-(54 * (2 * N - 3) * (63141 * N ^ 3 - 343882 * N ^ 2 + 645379 * N - 388606))','-(324 * (N - 3) * (4693 * N - 5417) * (2 * N - 3) * (2 * N - 5))']
out=[]
A=out.append
b0=L(b[0])
if which!='184': A("set_option maxRecDepth 20000 in")
A("set_option maxHeartbeats %d in"%(4000000 if which=='184' else 16000000))
A("/-- The differential equation of the diagonal series, read off coefficientwise. -/")
A("theorem ode (v W : PowerSeries ℚ) (hv : v = X * %s)"%PL)
A("    (hW : W * %s = 1) (k : ℕ) :"%UL)
terms=[]
for i in range(K+1):
    terms.append("%s * coeff (2 * (k + %d)) (%s)"%(pn[i].replace('N','((k : ℚ) + %d)'%K), K-i, b0))
A(Wp(' + '.join(terms)+' = 0 := by',4))
A("  have hXP : X * %s = v := hv.symm"%PL)
A("  have hv0 : constantCoeff v = 0 := by rw [hv]; simp")
A("  have hP0 : (%s : PowerSeries ℚ) ≠ 0 := by"%PL[1:-1])
A("    intro h")
A("    have := congrArg constantCoeff h")
A("    simp [hv0] at this")
A("  have hDv0 : d⁄dX ℚ v = %s + X * ((2 * v + 4 * v ^ 3) * d⁄dX ℚ v) := by"%PL)
A("    have h := congrArg (d⁄dX ℚ) hv")
A("    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero,")
A("      derivative_X, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h")
A("    linear_combination h")
A("  have hDv : X * d⁄dX ℚ v = v * %s * W := by"%PL)
A("    linear_combination (W * v) * hDv0 + (W * d⁄dX ℚ v) * hXP - (X * d⁄dX ℚ v) * hW")
A("  have hDW0 : d⁄dX ℚ W * %s = W * ((2 * v + 12 * v ^ 3) * d⁄dX ℚ v) := by"%UL)
A("    have h := congrArg (d⁄dX ℚ) hW")
A("    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,")
A("      smul_eq_mul, nsmul_eq_mul, D_ofNat, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h")
A("    linear_combination h")
A("  have hDW : X * d⁄dX ℚ W = W ^ 3 * (2 * v + 12 * v ^ 3) * v * %s := by"%PL)
A("    linear_combination (X * W) * hDW0 + (W ^ 2 * (2 * v + 12 * v ^ 3)) * hDv -")
A("      (X * d⁄dX ℚ W) * hW")
A("  obtain ⟨B, hB⟩ : ∃ B : PowerSeries ℚ, B = %s := ⟨_, rfl⟩"%b0)
A("  rw [← hB]")
# theta chain names
th=['B']
for j in range(1,deg+1): th.append('X * d⁄dX ℚ (%s)'%th[-1])
for j in range(1,deg+1):
    A("  have k%d : ∀ m : ℕ, coeff m (%s) = (m : ℚ) * coeff m (%s) :="%(j,th[j],th[j-1]))
    A("    fun m => coeff_theta _ m")
for j in range(1,deg+1):
    fv=sp.diff(b[j-1],v); fW=sp.diff(b[j-1],W)
    A("  have hd%d : d⁄dX ℚ (%s) ="%(j,L(b[j-1]) if True else ''))
    A(Wp("(%s) * d⁄dX ℚ v + (%s) * d⁄dX ℚ W := by"%(L(fv),L(fW)),6))
    A("    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, smul_eq_mul,")
    A("      nsmul_eq_mul, D_ofNat, Nat.reduceSub, pow_one, Nat.cast_ofNat]")
    A("    ring")
    A("  have hb%d : %s ="%(j,th[j]))
    A(Wp("%s := by"%L(b[j]),6))
    if j==1: A("    rw [hB, hd1]")
    else: A("    rw [hb%d, hd%d]"%(j-1,j))
    A(Wp("linear_combination (%s) * hDv + (%s) * hDW"%(L(fv),L(fW)),4))
for j in range(deg,0,-1):
    A("  generalize %s = B%d at *"%(th[j],j))
for i in range(1,K+1):
    A("  have hX%d : X ^ %d * %s ^ %d = v ^ %d * %s ^ %d := by"%(i,2*i,PL,2*K,2*i,PL,2*K-2*i))
    A("    have e : (X * %s) ^ %d = v ^ %d := by rw [hXP]"%(PL,2*i,2*i))
    A("    linear_combination (%s ^ %d) * e"%(PL,2*K-2*i))
# ode numerals version
def lin(i,cast):
    ts=[]
    for j in range(deg+1):
        cc=sp.Integer(l[i][j])
        if cc==0: continue
        ts.append(("((%d : ℤ) : PowerSeries ℚ) * %s"%(cc,Bn[j])) if cast else ("%s * %s"%(('(%d)'%cc) if cc<0 else str(cc),Bn[j])))
    return ' + '.join(ts)
def odeexpr(cast):
    ts=[]
    for i in range(K+1):
        if i==0: ts.append("(%s)"%lin(0,cast))
        else: ts.append("X ^ %d * (%s)"%(2*i,lin(i,cast)))
    return ' + '.join(ts)
def Rexpr(cast):
    if not r: return '0'
    ts=[]
    for i,cc in sorted(r.items()):
        ts.append(("((%d : ℤ) : PowerSeries ℚ) * X ^ %d"%(cc,2*i)) if cast else ("(%d) * X ^ %d"%(cc,2*i)))
    return ' + '.join(ts)
A("  have hode' :")
A(Wp(odeexpr(False)+' =',6))
A(Wp(Rexpr(False)+' := by',8))
A("    apply mul_left_cancel₀ (pow_ne_zero %d hP0)"%(2*K))
hBs=['hB']+['hb%d'%j for j in range(1,deg+1)]
comb=[]
for j in range(deg+1):
    dj=' + '.join(("%s * X ^ %d"%(('(%d)'%sp.Integer(l[i][j])) , 2*i)) for i in range(K+1) if l[i][j]!=0)
    comb.append("(%s ^ %d * (%s)) * %s"%(PL,2*K,dj,hBs[j]))
for i in range(1,K+1):
    ci=sp.expand(c[i]-r.get(i,0))
    comb.append("(%s) * hX%d"%(L(ci),i))
comb.append("(%s) * hW"%L(cW))
A(Wp("linear_combination "+' + '.join(comb),4))
A("  have hode :")
A(Wp(odeexpr(True)+' =',6))
A(Wp(Rexpr(True)+' := by',8))
A("    push_cast")
A("    linear_combination hode'")
for i in range(1,K+1):
    A("  have s%d : ∀ p : PowerSeries ℚ, coeff (2 * (k + %d)) (X ^ %d * p) = coeff (2 * (k + %d)) p := by"%(i,K,2*i,K-i))
    A("    intro p")
    A("    rw [coeff_X_pow_mul', if_pos (by omega)]")
    A("    congr 1")
A("  have h := congrArg (coeff (2 * (k + %d))) hode"%K)
ks=', '.join('k%d'%j for j in range(deg,0,-1))
ss=', '.join('s%d'%i for i in range(1,K+1))
extra=', coeff_X_pow' if r else ''
A("  simp only [map_add, %s, cn, %s, map_zero%s] at h"%(ss,ks,extra))
A("  push_cast at h")
if r:
    A("  simp only [show ∀ j : ℕ, 2 * (k + %d) = j ↔ False from fun j => by omega] at h"%K)
A("  linear_combination (1 / %d : ℚ) * h"%(2**deg))
open('partC_%s.lean'%which,'w').write('\n'.join(out)+'\n')
print(len('\n'.join(out)))

"""Generic generator: Mathar-type recurrences for coefficients of an algebraic power series G with
Pm(X, G) = 0.  Usage: import and call build(cfg)."""
import sympy as sp
from fractions import Fraction as Fr
x,Gs,n,tt,w=sp.symbols('x G n t w')

def series_from(Pm,g0,N):
    """coefficients of the power series root of Pm(x,G)=0 with constant term g0, mod x^(N+1)"""
    S=sp.diff(Pm,Gs)
    s0=S.subs({x:0,Gs:g0}); assert s0!=0
    cur=sp.Integer(g0)
    k=1
    while k<=N:
        k=min(2*k,N+1)
        num=sp.series(Pm.subs(Gs,cur),x,0,k).removeO()
        den=sp.series(S.subs(Gs,cur),x,0,k).removeO()
        inv=sp.series(1/den,x,0,k).removeO()
        cur=sp.expand(sp.series(cur-num*inv,x,0,k).removeO())
    return [cur.coeff(x,i) for i in range(N+1)]

def ffac(g):
    g=sp.expand(g); P=sp.Poly(g,tt)
    assert P.degree()<=2
    ga=P.coeff_monomial(tt**2); r=sp.expand(g-ga*tt*(tt-1))
    be=sp.Poly(r,tt).coeff_monomial(tt); al=sp.expand(r-be*tt)
    return int(al),int(be),int(ga)

def L(ex,vars_,names):
    ex=sp.expand(ex)
    if ex==0: return '0'
    pl_=sp.Poly(ex,*vars_)
    out=[]
    for mon,cc in sorted(pl_.terms(),reverse=True):
        cc=sp.Rational(cc); assert cc.q==1, cc
        fs=[]
        for s,kk in zip(vars_,mon):
            if kk==1: fs.append(names[s])
            elif kk>1: fs.append('%s ^ %d'%(names[s],kk))
        aa=abs(cc)
        t=str(aa) if not fs else (' * '.join(fs) if aa==1 else str(aa)+' * '+' * '.join(fs))
        out.append((' - ' if cc<0 else ' + ')+t)
    s=''.join(out)
    return s[3:] if s.startswith(' + ') else '-'+s[3:]

def wrap(s,ind=6,width=98):
    words=s.split(' '); lines=[]; cur=' '*ind
    for wd in words:
        if len(cur)+len(wd)+1>width and cur.strip(): lines.append(cur.rstrip()); cur=' '*ind+wd
        else: cur=cur+(' ' if cur.strip() else '')+wd
    lines.append(cur.rstrip()); return '\n'.join(lines)

def analyse(Pm,g0,c,n0,N=60):
    J=len(c)-1
    f=series_from(Pm,g0,N)
    for nn in range(n0,N+1):
        v=sum(c[j].subs(n,nn)*f[nn-j] for j in range(J+1))
        assert v==0,('recurrence fails at',nn,v)
    low=[nn for nn in range(0,n0) if sum(c[j].subs(n,nn)*(f[nn-j] if nn>=j else 0) for j in range(J+1))!=0]
    co=[ffac(c[j].subs(n,tt+j)) for j in range(J+1)]
    r=2 if any(q[2] for q in co) else 1
    A=sum(co[j][0]*x**j for j in range(J+1)); B=sum(co[j][1]*x**j for j in range(J+1)); Cc=sum(co[j][2]*x**j for j in range(J+1))
    # C(x) = L G truncated below n0
    Cx=sum(sum(c[j].subs(n,nn)*(f[nn-j] if nn>=j else 0) for j in range(J+1))*x**nn for nn in range(0,n0))
    S=sp.expand(sp.diff(Pm,Gs)); Px=sp.expand(sp.diff(Pm,x))
    w0=-Px
    Sx=sp.diff(S,x); SG=sp.diff(S,Gs); Pxx=sp.diff(Px,x); PxG=sp.diff(Px,Gs)
    E2=sp.expand(-(S*Sx*w0+SG*w0**2+S**2*Pxx+S*PxG*w0))
    d=3 if r==2 else 1
    total=sp.expand(S**d*(A*Gs-Cx)+B*x*S**(d-1)*w0+(Cc*x**2*E2 if r==2 else 0))
    q,rem=sp.div(sp.Poly(total,Gs,x),sp.Poly(Pm,Gs,x))
    assert rem.is_zero, 'not in the ideal'
    return dict(J=J,f=f,co=co,r=r,A=A,B=B,Cc=Cc,Cx=sp.expand(Cx),S=S,Px=Px,E2=E2,q=q.as_expr(),low=low,d=d,
                Sx=Sx,SG=SG,PxG=PxG,w0=w0)

NM={x:'X',Gs:'G'}
def LP(ex): return '('+L(ex,(x,Gs),NM)+')'

def build(cfg):
    Pm=cfg['Pm']; c=cfg['c']; n0=cfg['n0']; ident=cfg['id']; ns='OMA.S_'+ident.replace('-','_')
    R=analyse(Pm,cfg['g0'],c,n0)
    J=R['J']; r=R['r']; d=R['d']; co=R['co']
    S=R['S']; Px=R['Px']; w0=R['w0']
    # ---- statement
    terms=[]
    for j in range(J+1):
        cj=cfg['clean'][j]
        terms.append('(%s) * coeff %s G'%(cj.replace('N','(n : ℚ)'),'n' if j==0 else '(n - %d)'%j))
    body=' +\n        '.join(terms)
    stmt=f'''import Mathlib

/-!
{cfg['doc']}
-/

namespace {ns}

open PowerSeries

/-- {cfg['thmdoc']} -/
theorem main : ∀ G : PowerSeries ℚ, {cfg['eqn']} →
    ∀ n : ℕ, {n0} ≤ n →
      {body} = 0 := by
  sorry

end {ns}
'''
    # ---- proof
    def Pj(j):
        al,be,ga=co[j]
        s='((%d : ℤ) : PowerSeries ℚ) * G + ((%d : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ G)'%(al,be)
        if r==2: s+=' + ((%d : ℤ) : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ G))'%ga
        return '('+s+')'
    def xn(i,s):
        for _ in range(i): s='X * (%s)'%s
        return s
    lhs=' +\n      '.join(xn(j,Pj(j)) for j in range(J+1))
    CL=LP(R['Cx'])
    Cp=sp.Poly(R['Cx'],x)
    CZ='('+' + '.join('((%d : ℤ) : PowerSeries ℚ) * X ^ %d'%(int(Cp.coeff_monomial(x**i)),i) for i in range(n0))+')'
    SL=LP(S); w0L=LP(w0); PmL=LP(Pm)
    AL=LP(R['A']); BL=LP(R['B']); CcL=LP(R['Cc'])
    grouped=f'{SL} ^ {d} * ({AL} * G - {CL}) + {BL} * X * {SL} ^ {d-1} * ({SL} * G1)'
    plain=' +\n        '.join('X ^ %d * (%d * G + %d * (X * G1)%s)'%(j,co[j][0],co[j][1],(' + %d * (X ^ 2 * G2)'%co[j][2]) if r==2 else '') for j in range(J+1))
    if r==2:
        grouped+=f' + {CcL} * X ^ 2 * ({SL} ^ 3 * G2)'
    simpset='''Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg,
      Derivation.map_one_eq_zero, derivative_X, smul_eq_mul, nsmul_eq_mul, D_ofNat, Nat.cast_ofNat,
      Nat.reduceSub, pow_one'''
    r2block=''
    if r==2:
        K=sp.expand(S*R['Sx']+S*R['PxG'])
        r2block=f'''  have h2 := congrArg (d⁄dX ℚ) r1
  generalize hG2 : d⁄dX ℚ G1 = G2 at h2 ⊢
  simp only [{simpset}, hG1, hG2] at h2
  have r2 : {SL} ^ 3 * G2 = {LP(R['E2'])} := by
    linear_combination {SL} ^ 2 * h2 - ({LP(K)} + {LP(R['SG'])} * ({SL} * G1 + {w0L})) * r1
'''
    cPdef=f'''theorem cP (al be{' ga' if r==2 else ''} : ℤ) (G : PowerSeries ℚ) (p : ℕ) :
    coeff p ((al : PowerSeries ℚ) * G + (be : PowerSeries ℚ) * (X * d⁄dX ℚ G){' +'+chr(10)+'      (ga : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ G))' if r==2 else ''}) =
      ((al : ℚ) + be * p{' + ga * (p * ((p : ℚ) - 1))' if r==2 else ''}) * coeff p G := by
  rw [{'map_add, map_add, cn, cn, cn, th1, th2' if r==2 else 'map_add, cn, cn, th1'}]
  ring
'''
    th2def='''theorem th2 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ f)) = (m : ℚ) * ((m : ℚ) - 1) * coeff m f := by
  rcases m with _ | _ | m
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · rw [coeff_X_pow_mul', if_pos (by omega)]
    have e : m + 1 + 1 - 2 = m := by omega
    rw [e, coeff_derivative, coeff_derivative]
    push_cast
    ring

''' if r==2 else ''
    nsucc=J*(J+1)//2
    es='\n'.join('  have e%d : k + %d - %d = %s := by omega'%(j,n0,j,('k + %d'%(n0-j)) if n0>j else 'k') for j in range(1,J+1))
    proof=f'''import OMAStatements.S_{ident.replace('-','_')}
import Mathlib

/-!
{cfg['pdoc']}
-/

namespace {cfg['pns']}

open PowerSeries

theorem cn (c : ℤ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem th1 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X * d⁄dX ℚ f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

{th2def}{cPdef}
theorem D_ofNat (n : ℕ) [n.AtLeastTwo] :
    d⁄dX ℚ (no_index (OfNat.ofNat n) : PowerSeries ℚ) = 0 := by
  have h := (d⁄dX ℚ : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)).map_natCast (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The differential equation satisfied by `G`. -/
theorem ode (G : PowerSeries ℚ) (hP : {PmL} = 0) :
    {lhs} =
      {CZ} := by
  have hS : ({SL} : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    have h0 := congrArg constantCoeff hP
    {cfg['hS']}
  have h1 := congrArg (d⁄dX ℚ) hP
  generalize hG1 : d⁄dX ℚ G = G1 at h1 ⊢
  simp only [{simpset}, hG1, map_zero] at h1
  have r1 : {SL} * G1 = {w0L} := by
    linear_combination h1
{r2block}  have key : {SL} ^ {d} * (
        {plain} -
      {CL}) = 0 := by
    have e : {SL} ^ {d} * (
        {plain} -
      {CL}) =
        {grouped} := by
      ring
    rw [e, r1{', r2' if r==2 else ''}]
    linear_combination {LP(R['q'])} * hP
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h (pow_ne_zero _ hS)
  · push_cast
    linear_combination h

end {cfg['pns']}

open PowerSeries {cfg['pns']} in
theorem OMA.solution : type_of% @{ns}.main := by
  intro G hG n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + {n0} := ⟨n - {n0}, by omega⟩
  have hP : {PmL} = 0 := by
    linear_combination {cfg['hPlc']}
  have h := congrArg (coeff (k + {n0})) (ode G hP)
  have hX : ∀ i : ℕ, i < {n0} → coeff (k + {n0}) (X ^ i : PowerSeries ℚ) = 0 := by
    intro i hi
    rw [coeff_X_pow, if_neg (by omega)]
  have hC : coeff (k + {n0}) ({CZ} : PowerSeries ℚ) = 0 := by
    simp only [map_add, cn]
    rw [{', '.join('hX %d (by omega)'%i for i in range(n0))}]
    ring
  rw [hC, {', '.join(['map_add']*J)}, {', '.join(['coeff_succ_X_mul']*nsucc)}, {', '.join(['cP']*(J+1))}] at h
{es}
  rw [{', '.join('e%d'%j for j in range(1,J+1))}]
  push_cast at h ⊢
  linear_combination h
'''
    base='/tmp/claude-0/s3/oma/'
    open(base+'statements/%s.lean'%ident,'w').write(stmt)
    open(base+'proofs/%s.lean'%ident,'w').write(proof)
    print('written',ident,len(stmt),len(proof),'order',r,'C =',R['Cx'])
    return R

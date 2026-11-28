import sympy as sp, sys
X,v,W,m,n=sp.symbols('X v W m n')
B0s,B1s,B2s,B3s,B4s=sp.symbols('B0 B1 B2 B3 B4')
Bs=[B0s,B1s,B2s,B3s,B4s]
P=1+v**2+v**4
u=1-v**2-3*v**4
def theta(f):
    return sp.expand(sp.diff(f,v)*v*P*W + sp.diff(f,W)*W**3*(2*v+12*v**3)*v*P)
which=sys.argv[1]
if which=='184':
    B=W*(1+v**4)
    p=[33*n*(3*n-1)*(3*n-2), 11*(2047*n**3-10725*n**2+17192*n-8520), 9*(-4397*n**3-10169*n**2+110500*n-145368), -54*(2*n-5)*(5353*n**2-33313*n+53904), -115668*(2*n-5)*(2*n-7)*(n-4)]
    R=sp.Integer(0)
else:
    B=W*v**2*(1+v**4)
    p=[12*n*(1573*n-2085)*(3*n-1)*(3*n+1),(259519*n**4-6550685*n**3+19840883*n**2-20466403*n+6720078),-54*(2*n-3)*(63141*n**3-343882*n**2+645379*n-388606),-324*(n-3)*(4693*n-5417)*(2*n-3)*(2*n-5)]
    R=-192*4096*X**2-192*35721*X**4
deg=max(sp.Poly(q,n).degree() for q in p)
b=[sp.expand(B)]
for j in range(deg): b.append(theta(b[-1]))
K=len(p)-1
q=[sp.expand(2**deg*pi.subs(n,m/2)) for pi in p]
qt=[sp.Poly(sp.expand(q[i].subs(m,m+2*i)),m) for i in range(K+1)]
l=[[qt[i].coeff_monomial(m**j) for j in range(deg+1)] for i in range(K+1)]
def lean(e, vars_=(X,W,v)):
    """print polynomial e as Lean expression"""
    e=sp.expand(e)
    if e==0: return '0'
    pl=sp.Poly(e,*vars_)
    out=[]
    for mon,c in sorted(pl.terms(), reverse=True):
        c=sp.Integer(c)
        fs=[]
        for s,k in zip(vars_,mon):
            if k==1: fs.append(str(s))
            elif k>1: fs.append('%s ^ %d'%(s,k))
        a=abs(c)
        if not fs: t=str(a)
        elif a==1: t=' * '.join(fs)
        else: t=str(a)+' * '+' * '.join(fs)
        out.append((' - ' if c<0 else ' + ')+t)
    s=''.join(out)
    if s.startswith(' + '): s=s[3:]
    else: s='-'+s[3:]
    return s
def wrap(s, ind=6, width=96):
    words=s.split(' ')
    lines=[]; cur=' '*ind
    for w in words:
        if len(cur)+len(w)+1>width and cur.strip():
            lines.append(cur.rstrip()); cur=' '*ind+w
        else:
            cur=cur+(' ' if cur.strip() else '')+w
    lines.append(cur.rstrip())
    return '\n'.join(lines)
if __name__=='__main__':
    # S with generic B symbols
    S=sum(X**(2*i)*sum(l[i][j]*Bs[j] for j in range(deg+1)) for i in range(K+1)) - R
    sub={Bs[j]:b[j] for j in range(deg+1)}
    E=sp.expand(P**(2*K)*S.subs(sub))
    # reduce X: E = cY*(X^2 P^2 - v^2) + E0(v,W)
    cY,E0=sp.div(sp.Poly(E,X,v,W),sp.Poly(X**2*P**2-v**2,X,v,W))
    # sympy multivariate div may not eliminate X fully; do manual
    EX=sp.Poly(E,X)
    E0=sp.Integer(0); cYe=sp.Integer(0)
    for (k,),c in EX.terms():
        assert k%2==0
        i=k//2
        # c*X^{2i}: c must be divisible by P^{2i}
        cq,cr=sp.div(sp.Poly(c,v,W),sp.Poly(P**(2*i),v,W))
        assert cr.is_zero
        cq=cq.as_expr()
        E0+=cq*v**(2*i)
        # cq*P^{2i}*X^{2i} - cq*v^{2i} = cq*((P^2X^2)^i - (v^2)^i) = cq*(P^2X^2-v^2)*sum_{t<i} (P^2X^2)^t v^{2(i-1-t)}
        cYe+=cq*sum((P**2*X**2)**t*v**(2*(i-1-t)) for t in range(i))
    E0=sp.expand(E0); cYe=sp.expand(cYe)
    cW,rem=sp.div(sp.Poly(E0,W,v),sp.Poly(W*u-1,W,v))
    assert rem.is_zero, rem
    cW=cW.as_expr()
    assert sp.expand(E-(cYe*(X**2*P**2-v**2)+cW*(W*u-1)))==0
    print('ok terms: b',[len(sp.Poly(x,v,W).terms()) for x in b],'cY',len(sp.Poly(cYe,X,v,W).terms()),'cW',len(sp.Poly(cW,v,W).terms()))
    import pickle
    pickle.dump(dict(b=b,l=l,cY=cYe,cW=cW,deg=deg,K=K,R=R,q=q),open('cert%s.pkl'%which,'wb'))

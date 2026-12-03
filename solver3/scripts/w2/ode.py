import sympy as sp, sys
X,v,W,m,n=sp.symbols('X v W m n')
P=1+v**2+v**4
u=1-v**2-3*v**4
def theta(f):
    # theta v = v P W ; theta W = W^3 (2v+12v^3) v P
    return sp.expand(sp.diff(f,v)*v*P*W + sp.diff(f,W)*W**3*(2*v+12*v**3)*v*P)
which=sys.argv[1]
if which=='184':
    B=W*(1+v**4)
    p=[33*n*(3*n-1)*(3*n-2), 11*(2047*n**3-10725*n**2+17192*n-8520), 9*(-4397*n**3-10169*n**2+110500*n-145368), -54*(2*n-5)*(5353*n**2-33313*n+53904), -115668*(2*n-5)*(2*n-7)*(n-4)]
else:
    B=W*v**2*(1+v**4)
    p=[12*n*(1573*n-2085)*(3*n-1)*(3*n+1),(259519*n**4-6550685*n**3+19840883*n**2-20466403*n+6720078),-54*(2*n-3)*(63141*n**3-343882*n**2+645379*n-388606),-324*(n-3)*(4693*n-5417)*(2*n-3)*(2*n-5)]
deg=max(sp.Poly(q,n).degree() for q in p)
b=[B]
for j in range(deg): b.append(theta(b[-1]))
# q_i(m) = 2^deg * p_i(m/2); c_i = q_i(theta+2i) B: coefficient at index m' of c_i is q_i(m'+2i) b(m')
q=[sp.expand(2**deg*pi.subs(n,m/2)) for pi in p]
qt=[sp.Poly(sp.expand(q[i].subs(m,m+2*i)),m) for i in range(len(p))]
c=[sp.expand(sum(qt[i].coeff_monomial(m**j)*b[j] for j in range(deg+1))) for i in range(len(p))]
K=len(p)-1
# check: sum_i X^{2i} c_i = R(X): multiply by P^(2K): sum_i v^{2i} P^{2K-2i} c_i
E0=sp.expand(sum(v**(2*i)*P**(2*K-2*i)*c[i] for i in range(K+1)))
# reduce mod W*u-1: substitute W = 1/u
r=sp.cancel(sp.together(E0.subs(W,1/u)))
print('residual (should be poly R * P^2K):', sp.factor(r))

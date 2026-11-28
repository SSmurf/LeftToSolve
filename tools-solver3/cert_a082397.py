import sympy as sp
z,n=sp.symbols('z n')
def a(N): return sum((-1)**(k+1)*sp.binomial(N+1,k+1)*sp.binomial(k,(k-1)//2) for k in range(1,N+1))
av=[a(i) for i in range(0,40)]
print(av[:12])
c=[(n+2),(-3*n-2),-n,3*n]
for N in range(3,40):
    print(N, sum(c[j].subs(n,N)*av[N-j] for j in range(4))) if sum(c[j].subs(n,N)*av[N-j] for j in range(4))!=0 else None
D=1-z+z**2; Q=1+z**2
Sg=sum((-1)**j*c[j]*z**j*D**(3-j) for j in range(4))
for s in (1,2,3):
  for t in (0,1,2,3):
    # G = R E^s D^(n-2+t);  zG'-(n+2)G = E^(s+1) D^(n-3+t) [ z R' Q D - 2 s z^2 R D + (n-2+t) z R Q D' - (n+2) R Q D ]
    # target: (1+z) E D^(n-2) Sg  => bracket = (1+z) Q^s D^(1-t)... need polynomial: bracket * D^(t-1) = (1+z) Q^s Sg  (t>=1) or bracket = (1+z)Q^s D^(1-t) Sg (t<=1)
    for dg in range(2,14):
        r=sp.symbols('r0:%d'%(dg+1)); R=sum(r[i]*z**i for i in range(dg+1))
        br=z*sp.diff(R,z)*Q*D-2*s*z**2*R*D+(n-2+t)*z*R*Q*sp.diff(D,z)-(n+2)*R*Q*D
        if t>=1: eq=sp.expand(br*D**(t-1)-(1+z)*Q**s*Sg)
        else: eq=sp.expand(br-(1+z)*Q**s*D*Sg)
        sol=sp.solve(sp.Poly(eq,z).all_coeffs(),r,dict=True)
        if sol:
            print('s',s,'t',t,'deg',dg, sp.factor(sp.cancel(sp.together(R.subs(sol[0]))))); break

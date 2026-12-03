from sympy import *
n,x=symbols('n x')
D=expand((1-x)*(1-x**2))
c=[7168*n*(2*n-1)*(n-1), -64*(n-1)*(1759*n**2-5294*n+5112), 12*(7561*n**3-75690*n**2+165271*n-101070), 5*(110593*n**3-743946*n**2+1659971*n-1232778), 2680*(4*n-15)*(2*n-7)*(4*n-13)]
P=expand(sum(c[j]*x**j*D**j for j in range(5)))
for m in (1,2,3,4):
  for dg in range(3,17):
    r=symbols('r0:%d'%(dg+1))
    R=sum(r[i]*x**i for i in range(dg+1))
    # G = R * E^(n-m): xG'-nG = E^(n-m+1) [xR'D-(n-m)xRD'-nRD] ; need = P E^n  => bracket = P * D^(1-m)... only m=1 polynomial; for m>1 need bracket*D^(m-1) = P
    eq=expand((x*diff(R,x)*D-(n-m)*x*R*diff(D,x)-n*R*D)*D**(m-1)-P)
    sol=solve(Poly(eq,x).all_coeffs(),r,dict=True)
    if sol:
        Rs=factor(together(R.subs(sol[0])))
        print(m,dg,Rs); break

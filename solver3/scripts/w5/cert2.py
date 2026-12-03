from sympy import *
import time
n,x=symbols('n x')
D=expand((1-x)*(1-x**2))
c=[7168*n*(2*n-1)*(n-1), -64*(n-1)*(1759*n**2-5294*n+5112), 12*(7561*n**3-75690*n**2+165271*n-101070), 5*(110593*n**3-743946*n**2+1659971*n-1232778), 2680*(4*n-15)*(2*n-7)*(4*n-13)]
P=expand(sum(c[j]*x**j*D**j for j in range(5)))
k2=[16*(n-1)*n*(2*n-1)*(51*n**2-162*n+127), -(n-1)*(5457*n**4-22791*n**3+32144*n**2-17536*n+3072), -8*(2*n-3)*(4*n-7)*(4*n-5)*(51*n**2-60*n+16)]
P2=expand(sum(k2[j]*x**j*D**j for j in range(3)))
for name,PP in (('K',P2),('M',P)):
  for s in (-1,0,1):
    dg=degree(PP,x)+3*s
    r=symbols('r0:%d'%(dg+1))
    R=sum(r[i]*x**i for i in range(dg+1))
    eq=expand((x*diff(R,x)*D-(n+s)*x*R*diff(D,x)-n*R*D)-PP*D**(s+1))
    t=time.time()
    sol=solve(Poly(eq,x).all_coeffs(),r,dict=True)
    print(name,s,len(sol),time.time()-t,flush=True)
    if sol:
        Rs=factor(together(R.subs(sol[0])))
        print(Rs,flush=True); break

from sympy import *
q,g,c=symbols('q g c')
N=g*(1-q*c)-c
R=(1-q)*N*g-q*g**2-(1-q)*N**2
S=q*c**2-c+1
# reduce q*R mod S in c
quo,rem=div(Poly(expand(q*R),c),Poly(S,c))
print('rem deg',rem.degree())
al=rem.coeff_monomial(1); be=rem.coeff_monomial(c)
Q=expand(q*al**2+al*be+be**2)
P=q**6*g**4+q**3*(4*q-1)*(q-1)*g**3+q*(q-1)*(6*q**2-6*q+1)*g**2+(4*q-1)*(q-1)**2*g+(q-1)**2
print(factor(Q))
print(factor(P))
print('quo',factor(quo.as_expr()))
print('al',factor(al)); print('be',factor(be))

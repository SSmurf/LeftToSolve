import sympy as sp
z,k=sp.symbols('z k')
n=k+4
D=1-z+z**2
R0=(k+6)*z**3+(k+3)*z**2-(k+3)*z-(k+3)
B0=sp.expand(z*sp.diff(R0,z)*D+(n-1)*z*R0*sp.diff(D,z)-(n+2)*R0*D)
P=[(k+3)*(k+6),(k+3)*(3*k+14),-(k+3)*(k+4),-(k+3)*(3*k+12)]
rhs=sp.expand((1+z)*sum(P[j]*z**j*D**(3-j) for j in range(4)))
print(sp.expand(B0*(1+z**2)-rhs))
print(sp.Poly(B0,z,k).as_expr())

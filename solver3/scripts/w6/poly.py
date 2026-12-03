import sympy as sp
y=sp.symbols('y')
A=1+y+y**2; B=1-y**2
V=sp.expand(2*A**3*(1+2*y)*B+2*y*A**4)
Vp=sp.expand(sp.diff(V,y))
Tp=sp.expand(Vp*A**2*B+6*y*A**2*V)
X=y/A; u=A**2/B; v=V/B**3; t=Tp/B**5
co=[(0,1,-2,0),(-1,4,-3,-2),(0,27,26,4),(0,42,39,6)]
Psi=sum(X**j*(al+be*X*u+ga*X**2*(u**2+v)+de*X**3*(u**3+3*u*v+t)) for j,(al,be,ga,de) in enumerate(co))
print('Psi =',sp.simplify(Psi))
# check v,t are derivatives: dy/dx = u ; d/dx = u d/dy
assert sp.simplify(u*sp.diff(u,y)-v)==0 and sp.simplify(u*sp.diff(v,y)-t)==0
print('V =',V); print('Vp =',Vp); print('Tp =',Tp)

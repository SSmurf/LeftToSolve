from alg import *
Pm=sp.expand((Gs+x**2)*(1-x*Gs)-1)
c=[(n+1),(n+2),(n+9),(-82*n+203),5*(2*n-9),21*(2*n-11),(n-8),5*(n-9),21*(n-10)]
clean=['N + 1','N + 2','N + 9','-82 * N + 203','5 * (2 * N - 9)','21 * (2 * N - 11)','N - 8','5 * (N - 9)','21 * (N - 10)']
doc='''# A178520: ordered trees with no vertex of outdegree 2 whose two children are leaves (Mathar's recurrence)

Source: https://oeis.org/A178520
Credit: @SSmurf

A178520 (offset 0) is the number of ordered trees with `n` edges and with no vertex of outdegree 2
that has two leaves as its two children: 1, 1, 1, 4, 11, 32, 98, 309, 998, 3285, 10981, ….

The entry gives the generating function implicitly (E. Deutsch, FORMULA section):
`G = G(z)` satisfies `(G + z^2) * (1 - z*G) = 1`.

The conjecture formalized here (R. J. Mathar, Jan 28 2020, FORMULA section of A178520):

  D-finite with recurrence: (n+1)*a(n) + (n+2)*a(n-1) + (n+9)*a(n-2) + (-82*n+203)*a(n-3)
  + 5*(2*n-9)*a(n-4) + 21*(2*n-11)*a(n-5) + (n-8)*a(n-6) + 5*(n-9)*a(n-7) + 21*(n-10)*a(n-8) = 0.

Formalization notes.
* `a(n)` is the coefficient of `X^n` in the generating function `G`, a formal power series over
  `ℚ`. The equation `(G + X^2) * (1 - X*G) = 1` has exactly one power series solution (it reads
  `G = 1 - X^2 + X^3*G + X*G^2`, which determines the coefficients one after the other), so
  quantifying over all solutions `G` is the same as speaking about the generating function. Its
  first coefficients are 1, 1, 1, 4, 11, 32, 98, as in the entry.
* The recurrence involves `a(n-8)`, so it is stated for all `n ≥ 8`; it was checked numerically
  for `8 ≤ n ≤ 60`.'''
pdoc='''# Mathar's recurrence for A178520

Differentiating `(G + X^2) (1 - X G) = 1` gives `S G' = -P_X` with
`S = 1 - 2 X G - X^3`. The recurrence is the coefficient of `X^n` in a first-order linear
differential equation `A(X) G + B(X) X G' = C(X)` with polynomial `A`, `B`, `C` (`ode`): after
multiplying by `S`, this is a polynomial identity modulo the equation of `G`.'''
cfg=dict(id='oeis-a178520',Pm=Pm,g0=1,c=c,clean=clean,n0=8,doc=doc,pdoc=pdoc,pns='A178520Proof',
  thmdoc="Mathar's conjectured recurrence, for all `n ≥ 8`.",
  eqn='(G + X ^ 2) * (1 - X * G) = 1',
  hS='simp at h\'',
  hPlc='hG',
  hC='simp [cn, coeff_X_pow, coeff_one, coeff_X]')
R=build(cfg)
print(LP(R['S']))

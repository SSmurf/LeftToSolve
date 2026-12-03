import itertools, sys
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form
def test(mods):
    R=list(itertools.product(*[range(m) for m in mods]))
    idx={r:i for i,r in enumerate(R)}
    add=lambda a,b: tuple((x+y)%m for x,y,m in zip(a,b,mods))
    mul=lambda a,b: tuple((x*y)%m for x,y,m in zip(a,b,mods))
    rows=set()
    for c in R:
        for a in R:
            d=mul(c,a)
            row=[0]*len(R)
            row[idx[add(c,d)]]+=1; row[idx[c]]-=1; row[idx[d]]-=1
            rows.add(tuple(row))
    M=Matrix(list(rows))
    S=smith_normal_form(M,domain=ZZ)
    diag=[abs(S[i,i]) for i in range(min(S.shape))]
    nz=[d for d in diag if d!=0]
    free=len(R)-len(nz)
    tors=[d for d in nz if d!=1]
    print(mods,'|R|=',len(R),'free rank',free,'torsion',tors)
for mods in [(2,2),(2,2,2),(2,2,3),(4,2),(4,4),(2,2,4),(2,2,5),(6,6)]:
    test(mods)

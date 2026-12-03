import itertools, sys
# rings: product of components; each component F2[x]/(g) given by g as bitmask; elements bitmask ints
def polymulmod(a,b,g):
    dg=g.bit_length()-1; r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>dg&1: a^=g
    return r
def test(gs,name=''):
    degs=[g.bit_length()-1 for g in gs]
    comps=[range(1<<d) for d in degs]
    R=list(itertools.product(*comps)); idx={r:i for i,r in enumerate(R)}
    add=lambda a,b: tuple(x^y for x,y in zip(a,b))
    mul=lambda a,b: tuple(polymulmod(x,y,g) for x,y,g in zip(a,b,gs))
    rows=set()
    for c in R:
        for a in R:
            d=mul(c,a); s=add(c,d)
            v=(1<<idx[s])^(1<<idx[c])^(1<<idx[d])
            if v: rows.add(v)
    # rank over F2
    piv={}
    for v in rows:
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h]
            else: piv[h]=v; break
    dimA=len(R)-len(piv)
    print(name,gs,'|R|',len(R),'dim A/2 =',dimA,'dim R =',sum(degs))
    return dimA,sum(degs)
# x=2 (0b10), x+1=3
test([0b100,0b100],'F2[e]xF2[e]')
test([0b100,0b10,0b10],'F2[e]xF2xF2')
test([0b1000,0b100],'x^3,x^2')
test([0b1000,0b1000],'x^3,x^3')
test([0b111,0b10,0b10],'F4xF2xF2')
test([0b10000,0b10],'x^4 x F2')
test([0b10000,0b100],'x^4 x x^2')
test([0b100,0b100,0b100],'e^3')

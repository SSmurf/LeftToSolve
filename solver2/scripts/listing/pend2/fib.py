import sys
from itertools import permutations
n=int(sys.argv[1])
def mul(a,b): return tuple(a[b[i]] for i in range(n))
def inv(a):
    r=[0]*n
    for i,x in enumerate(a): r[x]=i
    return tuple(r)
def sign(p):
    s=1
    for i in range(n):
        for j in range(i+1,n):
            if p[i]>p[j]: s=-s
    return s
A=[p for p in permutations(range(n)) if sign(p)==1]
idn=tuple(range(n))
invs={g:inv(g) for g in A}
def conjclass(x): return {mul(mul(g,x),invs[g]) for g in A}
def gen(x,y):
    S={idn}; fr=[idn]
    while fr:
        nf=[]
        for g in fr:
            for h in (x,y):
                k=mul(g,h)
                if k not in S: S.add(k); nf.append(k)
        fr=nf
    return len(S)
done=set(); res=[]
for x in A:
    if x in done or x==idn: continue
    C=conjclass(x); done|=C
    for y in C:
        a,b=x,y; ok=True; per=0
        while True:
            a,b=b,mul(a,b); per+=1
            if b not in C: ok=False; break
            if (a,b)==(x,y): break
            if per>400: ok=False; break
        if ok and gen(x,y)==len(A):
            res.append((per,x,y))
    if res: break
res.sort(); print(len(res), res[:3])

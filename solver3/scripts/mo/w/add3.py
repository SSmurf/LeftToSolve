import itertools, sys
import numpy as np
def run(name, elems, add, mul, p=2):
    idx={r:i for i,r in enumerate(elems)}; n=len(elems)
    rows=set()
    for u in elems:
        for v in elems:
            c=mul(u,v)
            for a in elems:
                d=mul(mul(u,a),v); s=add(c,d)
                vec={}
                for k,cf in ((idx[s],1),(idx[c],-1),(idx[d],-1)):
                    vec[k]=(vec.get(k,0)+cf)%p
                t=tuple(sorted((k,x) for k,x in vec.items() if x))
                if t: rows.add(t)
    # rank mod p
    piv={}
    rk=0
    for t in rows:
        v=dict(t)
        while v:
            h=max(v)
            if h in piv:
                pv=piv[h]; f=v[h]*pow(pv[h],-1,p)%p
                for k,x in pv.items():
                    nv=(v.get(k,0)-f*x)%p
                    if nv: v[k]=nv
                    else: v.pop(k,None)
            else:
                piv[h]=v; break
    print(name,'|R|',n,'dim A/p',n-len(piv))
def mats(nn, q, pattern):
    # matrices nn x nn over Z/q with entries allowed where pattern true
    pos=[(i,j) for i in range(nn) for j in range(nn) if pattern(i,j)]
    els=[]
    for vals in itertools.product(range(q),repeat=len(pos)):
        m=[[0]*nn for _ in range(nn)]
        for (i,j),v in zip(pos,vals): m[i][j]=v
        els.append(tuple(tuple(r) for r in m))
    add=lambda a,b: tuple(tuple((a[i][j]+b[i][j])%q for j in range(nn)) for i in range(nn))
    mul=lambda a,b: tuple(tuple(sum(a[i][k]*b[k][j] for k in range(nn))%q for j in range(nn)) for i in range(nn))
    return els,add,mul
e,a,m=mats(2,2,lambda i,j:i<=j); run('T2(F2)',e,a,m)
e,a,m=mats(2,2,lambda i,j:True); run('M2(F2)',e,a,m)
e,a,m=mats(3,2,lambda i,j:i<=j); run('T3(F2)',e,a,m)
e,a,m=mats(2,3,lambda i,j:i<=j); run('T2(F3) p=3',e,a,m,3)
e,a,m=mats(2,4,lambda i,j:i<=j); run('T2(Z4) p=2',e,a,m,2)

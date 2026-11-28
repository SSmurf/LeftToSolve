import sys, math, json
from fractions import Fraction as F
from q2 import Q

def wsum(wts, word):
    t = 0*wts[0]
    for y in word: t = t + wts[y]
    return t

def analyze(spec, verbose=False):
    """spec: dict with
       d, r=(A,B), ell, c1, c2 (each (a,b) pairs meaning a+b sqrt d)
       levels: list of names; base: (level, word)
       edges: list of (src, dst, {0:[..],1:[..]})
       target: level
    """
    d = spec['d']; A,B = spec['r']; r = Q(A,B,d); ell = spec['ell']
    one = Q(1,0,d)
    wT = {ell: r-1, 1-ell: Q(-1,0,d)}
    wts = {spec['target']: wT}; mu = {}
    # derive weights backwards
    changed = True
    while changed:
        changed = False
        for i,(s,t,f) in enumerate(spec['edges']):
            if t in wts and i not in mu:
                p = wsum(wts[t], f[0]); q = wsum(wts[t], f[1])
                if s in wts:
                    m0 = p / wts[s][0]; m1 = q / wts[s][1]
                    if not (m0 == m1): return {'ok': False, 'why': f'eigen mismatch edge {i}: {m0} vs {m1}'}
                    mu[i] = m0
                else:
                    wts[s] = {0: p, 1: q}; mu[i] = one
                changed = True
    for i in range(len(spec['edges'])):
        if i not in mu: return {'ok': False, 'why': 'edge unreachable'}
        if not abs(float(mu[i])) <= 1.0000001: return {'ok': False, 'why': f'|mu|>1 {mu[i]}'}
    # variables (level, letter, side)
    INF = float('inf')
    lo = {}; hi = {}
    blev, bword = spec['base']
    basevals = []  # (level, letter, value Q)
    acc = Q(0,0,d)
    for y in bword:
        basevals.append((blev, y, acc)); acc = acc + wts[blev][y]
    maps = []  # (src level, x, dst level, y, mu, c)
    for i,(s,t,f) in enumerate(spec['edges']):
        for x in (0,1):
            acc = Q(0,0,d)
            for y in f[x]:
                maps.append((s,x,t,y,mu[i],acc)); acc = acc + wts[t][y]
    # numeric Kleene iteration
    for (L,y,v) in basevals:
        k=(L,y); fv=float(v)
        lo[k]=min(lo.get(k,INF),fv); hi[k]=max(hi.get(k,-INF),fv)
    for it in range(4000):
        ch=False
        for (s,x,t,y,m,c) in maps:
            if (s,x) not in lo: continue
            fm=float(m); fc=float(c)
            e1=fm*lo[(s,x)]+fc; e2=fm*hi[(s,x)]+fc
            a,b=min(e1,e2),max(e1,e2)
            k=(t,y)
            if k not in lo: lo[k]=a; hi[k]=b; ch=True
            else:
                if a<lo[k]-1e-13: lo[k]=a; ch=True
                if b>hi[k]+1e-13: hi[k]=b; ch=True
        if not ch: break
    if max(abs(v) for v in list(lo.values())+list(hi.values()))>1e6: return {'ok':False,'why':'diverges'}
    # exact: determine for each var the best source
    def cands(k, side):
        res=[]
        for (L,y,v) in basevals:
            if (L,y)==k: res.append(('base',v,float(v)))
        for (s,x,t,y,m,c) in maps:
            if (t,y)==k and (s,x) in lo:
                srcside = side if float(m)>0 else ('hi' if side=='lo' else 'lo')
                sv = (lo if srcside=='lo' else hi)[(s,x)]
                res.append((('map',(s,x),srcside,m,c), None, float(m)*sv+float(c)))
        return res
    exact={}
    keys=sorted(lo.keys())
    src={}
    for k in keys:
        for side in ('lo','hi'):
            cs=cands(k,side)
            best=(min if side=='lo' else max)(cs,key=lambda z:z[2])
            ties=[z for z in cs if abs(z[2]-best[2])<1e-9]
            bs=[z for z in ties if z[0]=='base']
            if bs: exact[(k,side)]=bs[0][1]
            else: src[(k,side)]=ties[0][0]  # ('map',(s,x),srcside,m,c)
    def resolve(key):
        path=[]; node=key
        while node not in exact and node not in path:
            path.append(node); _,sk,ss,m,c=src[node]; node=(sk,ss)
        if node not in exact:
            i=path.index(node); cyc=path[i:]
            M=Q(1,0,d); C=Q(0,0,d)
            for nd in cyc:
                _,sk,ss,m,c=src[nd]
                C=C+M*c; M=M*m
            exact[node]=C/(Q(1,0,d)-M)
        for nd in reversed(path):
            if nd in exact: continue
            _,sk,ss,m,c=src[nd]
            exact[nd]=m*exact[(sk,ss)]+c
    for k in keys:
        for side in ('lo','hi'): resolve((k,side))
    # sanity vs numeric, and exact verification of invariance
    for k in keys:
        if abs(float(exact[(k,'lo')])-lo[k])>1e-6 or abs(float(exact[(k,'hi')])-hi[k])>1e-6:
            return {'ok':False,'why':f'exact mismatch {k} {exact[(k,"lo")]} {lo[k]} {exact[(k,"hi")]} {hi[k]}'}
    att={}
    for (L,y,v) in basevals:
        k=(L,y)
        if not (exact[(k,'lo')]<=v and v<=exact[(k,'hi')]): return {'ok':False,'why':'base outside'}
        if v==exact[(k,'lo')]: att[(k,'lo')]=True
        if v==exact[(k,'hi')]: att[(k,'hi')]=True
    for (s,x,t,y,m,c) in maps:
        pos = m.sign()>0
        for side in ('lo','hi'):
            img = m*exact[((s,x),side)]+c
            if not (exact[((t,y),'lo')]<=img and img<=exact[((t,y),'hi')]):
                return {'ok':False,'why':'not invariant'}
    ch=True
    while ch:
        ch=False
        for (s,x,t,y,m,c) in maps:
            for side in ('lo','hi'):
                if att.get(((s,x),side)):
                    img = m*exact[((s,x),side)]+c
                    for tside in ('lo','hi'):
                        if img==exact[((t,y),tside)] and not att.get(((t,y),tside)):
                            att[((t,y),tside)]=True; ch=True
    T=spec['target']
    c1=Q(*spec['c1'],d); c2=Q(*spec['c2'],d)
    L_=exact[((T,ell),'lo')]+r-1; H_=exact[((T,ell),'hi')]+r-1
    la=att.get(((T,ell),'lo'),False); ha=att.get(((T,ell),'hi'),False)
    okl = (c1<L_) or (c1==L_ and not la)
    okh = (H_<c2) or (H_==c2 and not ha)
    return {'ok':True,'holds':okl and okh,'range':(L_,la,H_,ha),'exact':exact,'att':att,'wts':wts,'mu':mu,'keys':keys,
            'tight':(c1==L_, c2==H_)}

def word_fix(f, start, n):
    w=list(start)
    while len(w)<n:
        w=[y for x in w for y in f[x]]
    return w[:n]

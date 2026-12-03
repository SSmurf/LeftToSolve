import itertools, sys
def posets(n):
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    seen=set(); out=[]
    perms=list(itertools.permutations(range(n)))
    for mask in range(1<<len(pairs)):
        up=[0]*n  # up[i] bitmask of j with i<=j
        for i in range(n): up[i]=1<<i
        for t,(i,j) in enumerate(pairs):
            if mask>>t&1: up[i]|=1<<j
        ok=True
        for i in range(n):
            u=up[i]
            for j in range(n):
                if u>>j&1 and (up[j]&~u): ok=False;break
            if not ok: break
        if not ok: continue
        best=None
        for p in perms:
            # relabel: new index of old i is p[i]
            nu=[0]*n
            for i in range(n):
                v=0
                for j in range(n):
                    if up[i]>>j&1: v|=1<<p[j]
                nu[p[i]]=v
            t=tuple(nu)
            if best is None or t<best: best=t
        if best in seen: continue
        seen.add(best); out.append(best)
    return out
N=int(sys.argv[1])
with open('posets.txt','w') as fo:
    for n in range(1,N+1):
        ps=posets(n)
        print(n,len(ps),file=sys.stderr)
        for p in ps: fo.write(str(n)+' '+' '.join(map(str,p))+'\n')

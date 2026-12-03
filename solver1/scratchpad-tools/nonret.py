import itertools, sys
import numpy as np
exec(open('search.py').read().split("maxX=int")[0])
maxX=int(sys.argv[1])
P={n:posets(n) for n in range(1,maxX+1)}
allP=[p for n in range(1,maxX+1) for p in P[n]]
def fpp(X):
    M=mono(X,X)
    return all((M==np.arange(len(X))).any(axis=1))
FP=[p for p in allP if fpp(p)]
cnt=0
for X in allP:
    for Y in FP:
        if len(Y)>len(X) or len(Y)<2: continue
        M=mono(X,Y)
        UF=[M[i] for i in universal(M)]
        if not UF: continue
        S=mono(Y,X)
        for f in UF:
            hasSec=any(all(f[s[y]]==y for y in range(len(Y))) for s in S)
            if not hasSec:
                cnt+=1
                if cnt<=6: print('nonret X',X,'Y',Y,'f',f.tolist())
print('nonretraction universal',cnt)

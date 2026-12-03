import sys, random
sys.setrecursionlimit(10000)
pic=[[[0,1,1,1],[1,0,1,1],[1,1,0,1],[1,1,1,0]],
 [[1,1,1,0],[0,1,1,1],[1,0,1,1],[1,1,0,1]],
 [[1,1,0,1],[1,1,1,0],[0,1,1,1],[1,0,1,1]],
 [[1,0,1,1],[1,1,0,1],[1,1,1,0],[0,1,1,1]]]
B=[(k,i,j) for k in range(4) for i in range(4) for j in range(4) if pic[k][i][j]==1]
def agree(a,b): return [c for c in range(3) if a[c]==b[c]]
def ok(b,P):
    # lines available: set of differing coords c for which some q in P agrees on other two
    diffs=set()
    for q in P:
        ag=agree(b,q)
        if len(ag)==2: diffs.add(({0,1,2}-set(ag)).pop())
    if not diffs: return False
    for p in P:
        ag=agree(b,p)
        if len(ag)==3: return False
        if not any(c not in ag for c in diffs): return False
    return True
def check(l):
    for i in range(1,len(l)):
        if not ok(l[i],l[:i]): return False
    return True
best=None
def dfs(P,rem,depth=[0]):
    global best
    if not rem: return P
    cands=[b for b in rem if ok(b,P)]
    random.shuffle(cands)
    for b in cands[:3]:
        r=dfs(P+[b],[x for x in rem if x!=b])
        if r: return r
        depth[0]+=1
        if depth[0]>20000: return None
    return None
for seed in range(200):
    random.seed(seed)
    s=random.choice(B)
    r=dfs([s],[x for x in B if x!=s],[0])
    if r:
        assert check(r) and sorted(r)==sorted(B)
        print(seed, r); break
else: print("none")

import itertools, numpy as np
triples=[(1,2,3),(1,4,5),(1,6,7),(1,8,9),(2,6,10),(2,8,11),(2,12,5),(3,4,12),(3,7,10),(3,9,11),(4,7,14),(4,15,9),(5,8,15),(5,14,6),(6,8,13),(7,9,13),(10,11,13),(10,14,12),(11,12,15),(13,15,14)]
edges=list(itertools.combinations(range(6),2))
def tri(e1,e2,e3):
    s=set(e1)|set(e2)|set(e3)
    return len(s)==3 and len({e1,e2,e3})==3
assign={}
used=set()
order=[]
for t in triples:
    for v in t:
        if v not in order: order.append(v)
def ok():
    for t in triples:
        if all(v in assign for v in t):
            if not tri(*(assign[v] for v in t)): return False
        else:
            es=[assign[v] for v in t if v in assign]
            if len(es)==2 and len(set(es[0])|set(es[1]))!=3: return False
    return True
def bt(k):
    if k==len(order): return True
    v=order[k]
    for e in edges:
        if e in used: continue
        assign[v]=e; used.add(e)
        if ok() and bt(k+1): return True
        del assign[v]; used.discard(e)
    return False
print(bt(0)); print(assign)
def L(e):
    M=np.zeros((6,6)); M[e[0],e[1]]=1; M[e[1],e[0]]=-1; return M
base={v:L(assign[v]) for v in assign}
def br(a,b): return a@b-b@a
# solve signs greedily by propagation/brute force
for signs in itertools.product([1,-1],repeat=15):
    x={v:signs[v-1]*base[v] for v in range(1,16)}
    if all(np.array_equal(br(x[a],x[b]),x[c]) and np.array_equal(br(x[b],x[c]),x[a]) and np.array_equal(br(x[c],x[a]),x[b]) for a,b,c in triples):
        print(signs); break
else: print('no signs')

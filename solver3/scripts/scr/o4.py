import itertools
def mul(A,B): return tuple(tuple(sum(A[i][k]&B[k][j] for k in range(4))&1 for j in range(4)) for i in range(4))
def T(A): return tuple(zip(*A))
I=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
allm=[]
O=[]
for bits in range(1<<16):
    A=tuple(tuple((bits>>(4*i+j))&1 for j in range(4)) for i in range(4))
    if mul(A,T(A))==I: O.append(bits)
print(len(O))
Ib=sum(1<<(5*i) for i in range(4))
S=set(o^Ib for o in O)
print(len(S), 0 in S)
Sl=sorted(S-{0})
cnt=[0,0,0,0]
best=0
c2=0;c3=0;c4=0
for d1 in Sl:
    for d2 in Sl:
        if d2==d1 or (d1^d2) not in S: continue
        c2+=1
        for d3 in Sl:
            if d3 in (d1,d2,d1^d2): continue
            if (d1^d3) in S and (d2^d3) in S and (d1^d2^d3) in S:
                c3+=1
                sp={0,d1,d2,d3,d1^d2,d1^d3,d2^d3,d1^d2^d3}
                for d4 in Sl:
                    if d4 in sp: continue
                    if all((d4^x) in S for x in sp): c4+=1
print(c2,c3,c4)

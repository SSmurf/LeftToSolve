import sys
def count(V,adj):
    n=len(V); idx={v:i for i,v in enumerate(V)}
    nb=[0]*n
    for u in V:
        for w in adj(u):
            if w!=u:
                nb[idx[u]]|=1<<idx[w]; nb[idx[w]]|=1<<idx[u]
    full=(1<<n)-1
    def ok(S):
        if S==0: return False
        # connected
        start=S&-S; seen=start; fr=start
        while fr:
            b=fr&-fr; i=b.bit_length()-1; fr^=b
            new=nb[i]&S&~seen; seen|=new; fr|=new
        if seen!=S: return False
        # has cycle: edges >= vertices
        e=0; T=S
        while T:
            b=T&-T; i=b.bit_length()-1; T^=b
            e+=bin(nb[i]&S).count('1')
        return e//2>=bin(S).count('1')
    c=0
    for S in range(1,full):
        if ok(S) and ok(full^S): c+=1
    return c//2
for n in range(3,11):
    VM=list(range(2*n)); aM=lambda a:[(a+1)%(2*n),(a+n)%(2*n)]
    VP=[(i,j) for i in range(n) for j in range(2)]; aP=lambda a:[((a[0]+1)%n,a[1]),(a[0],1-a[1])]
    print(n,count(VM,aM),count(VP,aP)); sys.stdout.flush()

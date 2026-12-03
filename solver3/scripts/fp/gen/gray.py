import random,sys,json
def run(seed):
    rnd=random.Random(seed)
    n=8; N=256
    p=[i^(i>>1) for i in range(N)]
    def counts(p):
        c=[0]*n
        for i in range(N):
            c[(p[i]^p[(i+1)%N]).bit_length()-1]+=1
        return c
    c=counts(p)
    cost=lambda c: sum((x-32)**2 for x in c)
    T=30.0
    it=0
    import math
    while cost(c)>0 and it<4000000:
        it+=1
        i=rnd.randrange(N-1)
        a=(p[i]^p[i+1]).bit_length()-1
        b=rnd.randrange(n)
        if b==a: continue
        u=p[i]^(1<<b)
        j=p.index(u)
        if j<=i+1 or j>=N: continue
        nxt=p[(j+1)%N]
        if nxt!=p[i+1]^(1<<b): continue
        d=(c[a]-2-32)**2+(c[b]+2-32)**2-(c[a]-32)**2-(c[b]-32)**2
        if d<=0 or rnd.random()<math.exp(-d/T):
            p[i+1:j+1]=p[i+1:j+1][::-1]
            c[a]-=2; c[b]+=2
        T=max(0.5,T*0.999995)
    return p,c,it
res=[]
for seed in range(int(sys.argv[1]),int(sys.argv[2])):
    p,c,it=run(seed)
    ok=all(x==32 for x in c) and len(set(p))==256 and all(bin(p[i]^p[(i+1)%256]).count('1')==1 for i in range(256))
    # rotate so p[0]=0
    k=p.index(0); p=p[k:]+p[:k]
    t=[(p[i]^p[(i+1)%256]).bit_length()-1 for i in range(256)]
    inv=sum(1 for i in range(256) if t[i]==t[(i+2)%256])
    print(seed,ok,c,it,inv,flush=True)
    if ok: res.append((seed,inv,t,p))
json.dump(res,open('gray_%s.json'%sys.argv[1],'w'))

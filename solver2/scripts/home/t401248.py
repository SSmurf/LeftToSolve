import sys
N=2000000
# sieve divisors lists is heavy; do smallest prime factor and generate
spf=list(range(N+1))
for i in range(2,int(N**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
def divisors(n):
    ds=[1]
    while n>1:
        p=spf[n]; e=0
        while n%p==0: n//=p; e+=1
        ds=[d*p**k for d in ds for k in range(e+1)]
    return sorted(ds)
bad=[]
for n in range(1,N+1):
    if n%2: continue
    ds=divisors(n)
    blocks=[]; cur=[ds[0]]
    for d in ds[1:]:
        if d<=2*cur[-1]: cur.append(d)
        else: blocks.append(len(cur)); cur=[d]
    blocks.append(len(cur))
    if min(blocks)!=blocks[0]:
        bad.append((n,blocks))
        if len(bad)>5: break
print(bad)

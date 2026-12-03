import sys
def sieve(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
P=sieve(3000000)
res={}  # (period, residue, preperiod) -> (q,k)
for q in P:
    if q in (2,5): continue
    seq=[];seen={}
    v=10%q; r=0
    while v not in seen and r<70:
        seen[v]=r; seq.append(v); v=v*v%q; r+=1
    if v not in seen: continue
    pre=seen[v]; per=r-pre
    if per>24: continue
    for k in (1,3,7,9):
        t=(-k)%q
        for i in range(pre,r):
            if seq[i]==t:
                key=(per,i%per)
                if key not in res or res[key][2]>pre: res[key]=(q,k,pre)
for key in sorted(res): print(key,res[key])

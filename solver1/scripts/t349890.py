import sys
from collections import Counter
LIM=2_000_000
cnt=bytearray(LIM+1)
bad=[]
n=1
while True:
    e=n.bit_length()
    base=n*2**e-(4**e-1)//3
    # min value in row: base - n(n-1)/2
    if e>30: break
    lo=base-n*(n-1)//2
    if 4**e//24 > LIM*2: break
    for k in range(1,n+1):
        v=base-k*(k-1)//2
        if v<1: bad.append((n,k,v))
        elif v<=LIM:
            if cnt[v]: bad.append(('dup',n,k,v))
            cnt[v]=1
    n+=1
print('rows',n,'bad',bad[:10])
miss=[v for v in range(1,LIM//4) if not cnt[v]]
print('missing below',LIM//4, miss[:20])

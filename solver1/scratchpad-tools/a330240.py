# polys over GF(2) as python ints (bit i = coeff of X^i)
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
    return r
import sys
N=int(sys.argv[1])
A=[0,0,1,2]
for n in range(4,N):
    A.append(mul(1<<4,A[n-4])^mul(1<<2,A[n-3])^mul(2,A[n-2]))
print([bin(A[i])[2:][::-1] for i in range(12)])
print([A[i].bit_length()-1 for i in range(40)])
# span: gaussian elimination
basis={}  # pivot(lowest bit?) use highest bit
def reduce(v):
    while v:
        h=v.bit_length()-1
        if h in basis: v^=basis[h]
        else: return v
    return 0
for n in range(N):
    v=reduce(A[n])
    if v: basis[v.bit_length()-1]=v
D=int(sys.argv[2])
missing=[k for k in range(D) if reduce(1<<k)!=0]
print('degrees present as pivots up to',D,':',sorted(k for k in basis if k<D))
print('X^k not in span (k<%d):'%D, missing)

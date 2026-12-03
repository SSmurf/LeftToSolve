from math import isqrt, gcd
import sys
co=[49,-128,-298,320,1071,-1856,1140,-64,-321,192,-42,0,1]
def P(a,b):
    # b^12 * P(a/b)
    s=0
    for i,c in enumerate(co):
        s+=c*a**(12-i)*b**i
    return s
found=[]
H=1500
for b in range(1,H+1):
    for a in range(-H,H+1):
        if a==0 or gcd(a,b)!=1: continue
        if b==1 and abs(a)==1: continue
        v=P(a,b)
        if v>=0:
            r=isqrt(v)
            if r*r==v: found.append((a,b,r)); print(a,b,r); sys.stdout.flush()
print("done",found)

from math import isqrt
def iroot(t,c):
    r=int(round(t**(1.0/c))) if t<10**300 else 0
    if r==0:
        lo,hi=1,1<<(t.bit_length()//c+2)
        while lo<hi:
            mid=(lo+hi+1)//2
            if mid**c<=t: lo=mid
            else: hi=mid-1
        return (lo,False)
    while r**c>t: r-=1
    while (r+1)**c<=t: r+=1
    return (r,False)
mpz=int
import sys
sols=set()
# b=1,c=2: z^2 - z = x^3 + x  -> z = (1+sqrt(1+4(x^3+x)))/2
for x in range(1,3*10**6):
    D=1+4*(x**3+x); s=isqrt(D)
    if s*s==D and (1+s)%2==0: sols.add((x,x+(1+s)//2,(1+s)//2,3,1,2))
print("b1c2",sorted(sols)); sys.stdout.flush()
# general: for b in 1..6, c in b+1..12, x up to X: solve z^c - (x+z)^b = x^(b+c) ; z ~ x^((b+c)/c)
for b in range(1,7):
    for c in range(b+1,14):
        if (b,c)==(1,2): continue
        X = 20000 if (b+c)<=6 else (3000 if b+c<=10 else 600)
        for x in range(1,X):
            t=mpz(x)**(b+c)
            z0=int(iroot(t,c)[0])
            for z in range(max(z0-1,x+1),z0+60):
                if z**c == t+(x+z)**b: sols.add((x,x+z,z,b+c,b,c))
                if z**c > t+(x+z)**b and z>z0+2: break
print(sorted(sols))

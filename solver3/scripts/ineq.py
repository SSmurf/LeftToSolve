import numpy as np
worst=[]
for t in list(range(2,40))+[100,1000,10**4,10**6]:
    for w in list(range(2,60))+[100,300,1000]:
        r=1+1/(t*w**3)
        f=lambda z:(1-1/t)*z**w+z/t-1
        phi=np.linspace(0,2*np.pi,400001)
        v=np.abs(f(r*np.exp(1j*phi)))
        m=v.min(); f0=abs(f(r))
        ratio=m/f0
        worst.append((ratio,t,w,phi[v.argmin()]))
worst.sort()
print(worst[:15])

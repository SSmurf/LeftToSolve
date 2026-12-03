import random, math
def ratio(x):
    N=len(x)-1
    A=sum(x[1:]); E=sum(n**3*x[n]**2 for n in range(1,N+1))
    C=0.0
    for a in range(1,N+1):
        for b in range(1,N+1):
            if a+b<=N: C+=(a+b)*(a*a+a*b+b*b)*x[a]*x[b]*x[a+b]
    if A*E==0: return 0
    return C/(2*A*E)
best=0;bx=None
random.seed(1)
for N in range(2,13):
    for trial in range(300):
        x=[0]+[random.random()**3 for _ in range(N)]
        r=ratio(x)
        # local search
        step=0.5
        for it in range(400):
            i=random.randint(1,N)
            y=x[:]; y[i]=max(0,y[i]*math.exp(random.gauss(0,step)) if y[i]>0 else random.random()*0.1)
            ry=ratio(y)
            if ry>r: x,r=y,ry
            if it%100==99: step*=0.6
        if r>best: best=r;bx=(N,[round(v,4) for v in x])
    print(N,best,bx)

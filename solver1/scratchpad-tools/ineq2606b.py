import math,random
# projected gradient ascent on f(x)=C/(2AE) over x>=0, parametrize x=exp(u)
def CAE(x,N):
    A=sum(x[1:]); E=sum(n**3*x[n]**2 for n in range(1,N+1))
    C=0.0
    for a in range(1,N+1):
        xa=x[a]
        for b in range(1,N+1-a):
            C+=(a+b)*(a*a+a*b+b*b)*xa*x[b]*x[a+b]
    return C,A,E
def grad(x,N):
    C,A,E=CAE(x,N)
    gC=[0.0]*(N+1)
    for a in range(1,N+1):
        for b in range(1,N+1-a):
            w=(a+b)*(a*a+a*b+b*b)
            gC[a]+=w*x[b]*x[a+b]; gC[b]+=w*x[a]*x[a+b]; gC[a+b]+=w*x[a]*x[b]
    # d log f / d log x_n = x_n*(gC/C - 1/A - 2 n^3 x_n /E)
    g=[0.0]+[x[n]*(gC[n]/C-1/A-2*n**3*x[n]/E) for n in range(1,N+1)]
    return C/(2*A*E),g
for N in [12,20,30,45,60,80]:
    u=[0.0]+[-1.5*math.log(n) for n in range(1,N+1)]
    lr=0.5
    for it in range(3000):
        x=[0.0]+[math.exp(v) for v in u[1:]]
        r,g=grad(x,N)
        for n in range(1,N+1): u[n]+=lr*g[n]
    print(N,round(r,6),[round(math.exp(u[n]-u[1]),4) for n in (1,2,3,4,5,N//2,N-1,N)],flush=True)

import sys
def traj(x,E=12):
    D,s,N=2,1,3*x-1
    out=[]
    for e in range(0,E):
        A=24*x-11
        assert 3*s*s+A==4*D*N
        c1a = N<D; c1b = 4*N>=D; c2 = 3*s+3<=2*N+D
        out.append((e,D,s,D-s,N,int(c1a),int(c1b),int(c2), 'HIT' if (e>=1 and c1a and c1b and c2) else ''))
        if N%2==0: D,s,N=2*D,s,N//2
        else: D,s,N=2*D,2*D-s,(N+3*(D-s))//2
    return out
for x in [1,2,3,4,5,6,7,20,21,22,1000,1001,123456]:
    print('x=',x)
    for o in traj(x, 14): print('   ',o)

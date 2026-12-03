import sys
def run(code,T):
    on={(0,0)}; hist=[on]
    for t in range(T):
        cand=set()
        for (i,j) in on:
            for d in [(0,0),(1,0),(-1,0),(0,1),(0,-1)]: cand.add((i+d[0],j+d[1]))
        # background all-OFF: does code bit 0 set? then OFF cells with 0 nbrs turn on -> infinite
        new=set()
        R=t+1
        for i in range(-R-1,R+2):
            for j in range(-R-1,R+2):
                c=(i,j) in on; s=sum((i+a,j+b) in on for a,b in [(1,0),(-1,0),(0,1),(0,-1)])
                if (code>>(c+2*s))&1: new.add((i,j))
        on=new; hist.append(on)
    return hist
code=int(sys.argv[1]); T=int(sys.argv[2])
h=run(code,T)
print('bit0',code&1)
for t in range(T+1):
    print(t,''.join('1' if (k,0) in h[t] else '0' for k in range(0,t+1)))

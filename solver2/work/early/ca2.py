import sys
code=int(sys.argv[1]); T=int(sys.argv[2])
# full simulation on big window with correct background handling
W=T+3
bg=False
grid={}
def get(g,i,j,bg): return g.get((i,j),bg)
cur={(0,0):True}; bgc=False
for t in range(T):
    new={}
    for i in range(-W,W+1):
        for j in range(-W,W+1):
            c=get(cur,i,j,bgc); s=sum(get(cur,i+a,j+b,bgc) for a,b in [(1,0),(-1,0),(0,1),(0,-1)])
            new[(i,j)]=bool((code>>(int(c)+2*s))&1)
    bgn=bool((code>>(int(bgc)+2*4*int(bgc)))&1)
    cur=new; bgc=bgn
print('t',T,'bg',bgc)
for j in range(T,-T-1,-1):
    print(''.join('#' if get(cur,i,j,bgc) else '.' for i in range(-T,T+1)))

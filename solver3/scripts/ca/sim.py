import sys
code=int(sys.argv[1]); T=int(sys.argv[2])
R=T+3
def step(g,bg):
    # g dict over [-R,R]^2, bg background value
    ng={}
    for i in range(-R,R+1):
        for j in range(-R,R+1):
            def v(x,y):
                return g.get((x,y),bg)
            c=v(i,j); s=v(i+1,j)+v(i-1,j)+v(i,j+1)+v(i,j-1)
            ng[(i,j)]=(code>>(c+2*s))&1
    nbg=(code>>(bg+2*4*bg))&1
    return ng,nbg
g={(i,j):int(i==0 and j==0) for i in range(-R,R+1) for j in range(-R,R+1)}; bg=0
for t in range(T+1):
    if t>=int(sys.argv[3]):
        print("t=",t,"bg=",bg)
        for j in range(t+1,-t-2,-1):
            print(''.join('#' if g[(i,j)] else '.' for i in range(-t-1,t+2)))
    g,bg=step(g,bg)

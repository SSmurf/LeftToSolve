# x^4 + 3 y^4 = z^4 + t^4, all positive
import sys
N=int(sys.argv[1])
p4=[i**4 for i in range(N+1)]
S={}
for z in range(1,N+1):
    for t in range(z,N+1):
        S.setdefault(p4[z]+p4[t],(z,t))
found=0
for y in range(1,N+1):
    for x in range(1,N+1):
        v=p4[x]+3*p4[y]
        if v in S:
            print('SOL',x,y,S[v]); found+=1
            if found>5: sys.exit()
print('done',N)

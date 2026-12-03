import math,time
t=time.time()
# mse-16887: x^4+y^4+1=z^2
found=[]
L=3000
for x in range(1,L):
    x4=x**4
    for y in range(x,L):
        n=x4+y**4+1
        r=math.isqrt(n)
        if r*r==n: found.append((x,y,r))
print('16887',found[:5],time.time()-t)

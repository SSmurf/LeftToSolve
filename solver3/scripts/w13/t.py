from sympy import *
N=16
y=[1]; z=[1,-1]
for k in range(N):
    y.append(-y[k]-z[k])
    z.append(2*(k+1)*z[k+1]+2*(k+1)*z[k]-y[k+1])
a=[z[n]+y[n]-(n+2)*(-1)**n for n in range(N)]
print(a)
for n in range(4,N):
    v=(-n+2)*a[n]+(2*n**2-8*n+7)*a[n-1]+(6*n**2-18*n+11)*a[n-2]+(n-1)*(6*n-11)*a[n-3]+2*(n-1)*(n-2)*a[n-4]
    print(n,v,end='; ')
m,y0,z0,z1,e=symbols('m y0 z0 z1 e')
y={0:y0}; z={0:z0,1:z1}
for k in range(0,5):
    y[k+1]=expand(-y[k]-z[k])
    if k+2 not in z:
        z[k+2]=expand(2*(m+k+1)*z[k+1]+2*(m+k+1)*z[k]-y[k+1])
def av(k): return z[k]+y[k]-(m+k+2)*(-1)**k*e
n=m+4
v=(-n+2)*av(4)+(2*n**2-8*n+7)*av(3)+(6*n**2-18*n+11)*av(2)+(n-1)*(6*n-11)*av(1)+2*(n-1)*(n-2)*av(0)
print(); print(factor(expand(v)))

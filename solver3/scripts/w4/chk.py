import sympy as sp
rows=[[1],[1,0,1]]
for m in range(2,140):
    p=rows[-1]; L=len(p)+2
    rows.append([(p[k] if k<len(p) else 0)+(p[k-1] if 1<=k and k-1<len(p) else 0)+(p[k-2] if 2<=k and k-2<len(p) else 0) for k in range(L)])
a=[None]+[rows[2*n-1][n] for n in range(1,60)]
print(a[1:9])
n=sp.symbols('n')
p=[9*n*(10833*n-26779)*(3*n-4)*(3*n-2), -3*(n-1)*(749757*n**3+509641*n**2-11324756*n+13648560), -2*(2*n-5)*(4152209*n**3-25903434*n**2+56589136*n-40818816), -36*(n-3)*(85207*n-129510)*(2*n-5)*(2*n-7)]
print([sum(p[i].subs(n,j)*a[j-i] for i in range(4)) for j in range(4,10)])
print(all(sum(p[i].subs(n,j)*a[j-i] for i in range(4))==0 for j in range(4,59)))

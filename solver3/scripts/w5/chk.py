from sympy import *
n=symbols('n')
c=[7168*n*(2*n-1)*(n-1), -64*(n-1)*(1759*n**2-5294*n+5112), 12*(7561*n**3-75690*n**2+165271*n-101070), 5*(110593*n**3-743946*n**2+1659971*n-1232778), 2680*(4*n-15)*(2*n-7)*(4*n-13)]
def a(N): return sum(binomial(2*N-2*k-1,N-2*k)*binomial(N+k-1,k) for k in range(N//2+1)) if N>0 else 1
for N in range(4,12):
    print(N, sum(c[j].subs(n,N)*a(N-j) for j in range(5)))
# Kotesovec order 2
for N in range(2,30):
    v=16*(N-1)*N*(2*N-1)*(51*N**2-162*N+127)*a(N) - ((N-1)*(5457*N**4-22791*N**3+32144*N**2-17536*N+3072)*a(N-1)+8*(2*N-3)*(4*N-7)*(4*N-5)*(51*N**2-60*N+16)*a(N-2))
    assert v==0,N
print('kotesovec ok')

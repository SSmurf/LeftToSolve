from fractions import Fraction as F
import math
class Q:
    """a + b*sqrt(d)"""
    __slots__=('a','b','d')
    def __init__(s,a,b=0,d=2):
        s.a=F(a); s.b=F(b); s.d=d
    def _c(s,o):
        if not isinstance(o,Q): o=Q(o,0,s.d)
        assert o.d==s.d
        return o
    def __add__(s,o): o=s._c(o); return Q(s.a+o.a,s.b+o.b,s.d)
    __radd__=__add__
    def __neg__(s): return Q(-s.a,-s.b,s.d)
    def __sub__(s,o): o=s._c(o); return Q(s.a-o.a,s.b-o.b,s.d)
    def __rsub__(s,o): return s._c(o)-s
    def __mul__(s,o): o=s._c(o); return Q(s.a*o.a+s.b*o.b*s.d, s.a*o.b+s.b*o.a, s.d)
    __rmul__=__mul__
    def inv(s):
        n=s.a*s.a-s.b*s.b*s.d
        return Q(s.a/n,-s.b/n,s.d)
    def __truediv__(s,o): o=s._c(o); return s*o.inv()
    def sign(s):
        a,b,d=s.a,s.b,s.d
        if b==0: return (a>0)-(a<0)
        if a==0: return (b>0)-(b<0)
        if a>0 and b>0: return 1
        if a<0 and b<0: return -1
        # opposite signs: compare a^2 vs b^2 d
        c=a*a-b*b*d
        if a>0: return (c>0)-(c<0)
        return (c<0)-(c>0)
    def __eq__(s,o): return (s-o).sign()==0
    def __lt__(s,o): return (s-o).sign()<0
    def __le__(s,o): return (s-o).sign()<=0
    def __gt__(s,o): return (s-o).sign()>0
    def __ge__(s,o): return (s-o).sign()>=0
    def __float__(s): return float(s.a)+float(s.b)*math.sqrt(s.d)
    def __repr__(s): return f"({s.a}+{s.b}√{s.d})"
    def __hash__(s): return hash((s.a,s.b,s.d))
def _rtruediv(s,o): return s._c(o)/s
Q.__rtruediv__=_rtruediv

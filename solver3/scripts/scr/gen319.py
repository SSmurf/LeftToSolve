import itertools
def mul(A,B): return tuple(tuple(sum(A[i][k]&B[k][j] for k in range(4))&1 for j in range(4)) for i in range(4))
def T(A): return tuple(zip(*A))
I=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
O=[]
for bits in range(1<<16):
    A=tuple(tuple((bits>>(4*i+j))&1 for j in range(4)) for i in range(4))
    if mul(A,T(A))==I: O.append(bits)
Ib=sum(1<<(5*i) for i in range(4))
Ld=sorted(o^Ib for o in O)
def cmp(x): return (x&7)|(((x>>4)&7)<<3)|(((x>>8)&7)<<6)
assert len(set(cmp(x) for x in Ld))==48
mask=sum(1<<cmp(x) for x in Ld)
def test(x): return (mask>>cmp(x))&1
# verify pruned search
c=0
for a in Ld:
    if a==0: continue
    for b in Ld:
        if b==0 or a^b==0 or not test(a^b): continue
        for cc in Ld:
            if cc==0 or a^cc==0 or b^cc==0 or a^b^cc==0: continue
            if not(test(a^cc) and test(b^cc) and test(a^b^cc)): continue
            sp=[0,a,b,a^b,cc,a^cc,b^cc,a^b^cc]
            for d in Ld:
                if any(d^x==0 for x in sp): continue
                if all(test(d^x) for x in sp[1:]): c+=1
print("quads",c)
lo=mask&((1<<256)-1); hi=mask>>256
# quad statement
names=['m0','m1','m2','m3']
lines=[]; args=[]
for k in range(4):
    lines.append(f"    ∀ {names[k]} ∈ Ld, {names[k]} ≠ 0 →")
    args += [names[k], f"hm{k}", f"n{k}"]
    for r in range(1,k+1):
        for Tt in itertools.combinations(range(k), r):
            idx=list(Tt)+[k]
            ex=" ^^^ ".join(names[i] for i in idx)
            tag="".join(str(i) for i in idx)
            lines.append(f"    {ex} ≠ 0 → test ({ex}) = true →")
            args += [f"(t{tag}).2", f"(t{tag}).1"]
stmt="\n".join(lines)+"\n    False"
subs=[]
for r in range(2,5):
    for Tt in itertools.combinations(range(4), r):
        tag="".join(str(i) for i in Tt)
        vec=",".join('1' if i in Tt else '0' for i in range(4))
        dsum=" + ".join(f"d {i}" for i in Tt)
        ex=" ^^^ ".join(names[i] for i in Tt)
        lt="hl0" if False else None
        # lt proof
        p=f"hl{Tt[0]}"
        for i in Tt[1:]: p=f"(xlt {p} hl{i})"
        rw=", ".join(["dec_xor"]*(r-1)+[f"e{i}" for i in Tt])
        subs.append(f"  have t{tag} := sub' ({dsum}) (by simpa [Fin.sum_univ_four] using ho ![{vec}])\n    (by simpa [Fin.sum_univ_four] using hn ![{vec}] (by decide)) ({ex}) {p} (by rw [{rw}])")
def chunks(L,n=12):
    return ",\n  ".join(", ".join(str(x) for x in L[i:i+n]) for i in range(0,len(L),n))
open('gen319.out','w').write(f"LD:\n  {chunks(Ld)}\nHI={hi}\nLO={lo}\nSTMT:\n{stmt}\nSUBS:\n"+"\n".join(subs)+"\nARGS:\n"+" ".join(args)+"\n")

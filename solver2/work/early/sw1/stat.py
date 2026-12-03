import re,bisect
tot=clean=steps=cs=0
for l in open('progress.txt'):
    m=re.match(r'(\S+) done (\d+)',l)
    if not m: continue
    f=m.group(1); es=sorted({int(x.group(1)) for x in re.finditer(re.escape(f)+r':(\d+):\d+: error',open(f[:-5]+'.out',errors='replace').read())})
    beg=fs=None; n=0
    for i,l2 in enumerate(open(f).read().split('\n'),1):
        if l2.startswith('-- BEGIN '): beg=i; fs=None; n=0
        elif l2.startswith('-- STEP '):
            n+=1
            if fs is None: fs=i
        elif l2.startswith('-- END '):
            tot+=1; steps+=n
            j=bisect.bisect_left(es,beg)
            if not (j<len(es) and es[j]<=fs): clean+=1; cs+=n
print(tot,clean,steps,cs)

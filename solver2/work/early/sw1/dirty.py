import re,bisect
for l in open('progress.txt'):
    m=re.match(r'(\S+) done (\d+)',l)
    if not m: continue
    f=m.group(1); es=sorted({int(x.group(1)) for x in re.finditer(re.escape(f)+r':(\d+):\d+: error',open(f[:-5]+'.out',errors='replace').read())})
    beg=fs=None
    for i,l2 in enumerate(open(f).read().split('\n'),1):
        if l2.startswith('-- BEGIN '): beg=i; fs=None; name=l2[9:].strip()
        elif l2.startswith('-- STEP '):
            if fs is None: fs=i
        elif l2.startswith('-- END '):
            j=bisect.bisect_left(es,beg)
            if (j<len(es) and es[j]<=fs): print(name)

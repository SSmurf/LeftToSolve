import re,sys,glob,os
done={}
for l in open('/tmp/claude-0/sw2/progress.txt'):
    m=re.match(r'(\S+) done (\d+)',l)
    if m: done[m.group(1)]=int(m.group(2))
hits=[]
for f,code in sorted(done.items()):
    if code in (137,124): print('BAD',f,code,file=sys.stderr); continue
    out=f[:-5]+'.out'
    errs=set(); last=0
    for l in open(out,errors='replace'):
        m=re.match(re.escape(f)+r':(\d+):\d+: (error|warning)',l)
        if m:
            last=max(last,int(m.group(1)))
            if m.group(2)=='error': errs.add(int(m.group(1)))
    lines=open(f).read().split('\n')
    if last < len(lines)-80: print('CUT?',f,last,len(lines),code,file=sys.stderr)
    es=sorted(errs)
    import bisect
    def anyerr(a,b):
        i=bisect.bisect_left(es,a); return i<len(es) and es[i]<=b
    beg=None; firststep=None; cur=None
    for i,l in enumerate(lines,1):
        if l.startswith('-- BEGIN '): beg=i; firststep=None
        elif l.startswith('-- STEP '):
            if firststep is None: firststep=i
            cur=(l[8:].strip(),i)
        elif l.startswith('-- ENDSTEP '):
            name,s=cur
            if i<last and not anyerr(s,i) and not anyerr(beg,firststep):
                hits.append((name,f))
for h in hits: print(h[0],h[1])

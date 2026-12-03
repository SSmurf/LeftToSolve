import re,glob
ok=[]
for f in sorted(glob.glob('/tmp/claude-0/auto5/c*.lean')):
    lines=open(f).read().split('\n')
    blocks=[]; cur=None
    for n,l in enumerate(lines,1):
        m=re.match(r'-- BEGIN (\S+)',l)
        if m: cur=[m.group(1),n,None]
        m=re.match(r'-- END (\S+)',l)
        if m and cur: cur[2]=n; blocks.append(cur); cur=None
    import os
    if not os.path.exists(f[:-5]+'.out') or not any(l.startswith(f) for l in open('/tmp/claude-0/auto5/progress.txt').readlines()+open('/tmp/claude-0/auto5/progress2.txt').readlines()): continue
    out=open(f[:-5]+'.out').read()
    errs=[int(m.group(1)) for m in re.finditer(re.escape(f)+r':(\d+):\d+: error',out)]
    timeout = 'Terminated' in out or out.strip()==''
    for i,a,b in blocks:
        if not any(a<=e<=b for e in errs): ok.append((i, f.split('/')[-1], 'EMPTYOUT' if out.strip()=='' else ''))
for x in ok: print(*x)

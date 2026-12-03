import re,glob,os
wins=[]
for f in sorted(glob.glob('/tmp/claude-0/s3/short/b*.lean')):
    o=f+'.out'
    if not os.path.exists(o): continue
    lines=open(f).read().split('\n')
    rng={};cur=None
    for k,l in enumerate(lines,1):
        m=re.match(r'-- BEGIN (\S+)',l)
        if m: cur=m.group(1); rng[cur]=[k,None]
        m=re.match(r'-- END (\S+)',l)
        if m: rng[m.group(1)][1]=k
    out=open(o).read()
    errs=[int(m.group(1)) for m in re.finditer(r'\.lean:(\d+):\d+: error',out)]
    complete = 'done '+f in open('/tmp/claude-0/s3/short/progress.txt').read() if os.path.exists('/tmp/claude-0/s3/short/progress.txt') else False
    if not complete: continue
    for i,(a,b) in rng.items():
        if b is None: continue
        if not any(a<=e<=b for e in errs) and 'sorry' not in '\n'.join(lines[a-1:b]): wins.append(i)
print(len(wins)); print(' '.join(wins))

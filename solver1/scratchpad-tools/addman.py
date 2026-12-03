import json,sys,hashlib,shutil,os
S='/tmp/claude-0/work/scratch/'; P='/tmp/claude-0/work/pool/'
d=json.load(open(S+'win1.json'))+json.load(open(S+'win2.json'))
by={x[0]:x for x in d}
man='/mnt/project-files/lefttosolve/solver1/send_at_merge.txt'
have=set(l.split('|')[0].strip() for l in open(man) if '|' in l)
src=sys.argv[1]
for i in sys.argv[2:]:
    if i in have: print('already',i); continue
    oj=json.load(open(P+'pp/%s.out.json'%i))
    if oj.get('verdict')!='accepted': print('NOT accepted',i); continue
    pr=int(open(P+src+'/%s.pr'%i).read().split()[0])
    x=by.get(pr)
    au,t=(x[2],x[3][:5]) if x else ('?','?')
    dst='/mnt/project-files/lefttosolve/solver1/%s.lean'%i
    shutil.copyfile(P+'pp/%s.lean'%i,dst)
    b=open(dst,'rb').read()
    row='%s | #%d (%s, %s) | #none | %d | %s | %s\n'%(i,pr,au,t,len(b),hashlib.sha256(b).hexdigest(),dst)
    open(man,'a').write(row); print(row.strip())

#!/usr/bin/env python3
# reg.py <id>... : run chk.sh for each id; on success register in send_at_merge.txt
import sys,subprocess,json,hashlib,os,time
good=json.load(open('/tmp/claude-0/s3/mo/fut/good.json'))
REG='/tmp/claude-0/s3/fp/registry.json'
try: reg=json.load(open(REG))
except Exception: reg={}
for i in sys.argv[1:]:
    r=subprocess.run(['/tmp/claude-0/s3/fp/chk.sh',i],capture_output=True,text=True)
    print(i,'|',r.stdout.strip()[:300])
    if 'staged' not in r.stdout: continue
    f='/mnt/project-files/lefttosolve/solver3/%s.proof.lean'%i
    b=open('/tmp/claude-0/s3/fp/%s.lean'%i,'rb').read()
    v=good[i]; st=v['st'][0]
    pol='disproof' if b'OMA.disproof' in b else 'proof'
    reg[i]=dict(st='#%d (%s, %s)'%(st[0],st[1],st[2]), rej=' '.join('#%d'%x[0] for x in v['rej']) or '-', n=len(b), sha=hashlib.sha256(b).hexdigest(), f=f, pol=pol, sthash=st[3])
    json.dump(reg,open(REG,'w'),indent=0)
lines=['# solver 3: proofs to send the moment the statement merges. Columns: id | statement PR (author, created UTC) | rejected early proof PRs | bytes | sha256 | file',
       '# every file passed tools/check.sh locally against the statement text taken from the statement PR head (never from a proof PR)']
for i,v in reg.items():
    lines.append('%s | %s | %s | %d | %s | %s'%(i,v['st'],v['rej'],v['n'],v['sha'],v['f']))
open('/mnt/project-files/lefttosolve/solver3/send_at_merge.txt','w').write('\n'.join(lines)+'\n')
print(len(reg),'registered')

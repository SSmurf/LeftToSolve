import json,subprocess,sys,re,time
# outcome.py [await file]: for each staged id whose statement merged, decide SEND / WAIT / TAKEN from the early PRs' fate
f=sys.argv[1] if len(sys.argv)>1 else '/tmp/claude-0/work/scratch/await.txt'
items=[l.split() for l in open(f) if l.strip() and not l.startswith('#')]
rows={}
for s in ('solver1','solver2','solver3'):
    for l in open('/mnt/project-files/lefttosolve/%s/send_at_merge.txt'%s):
        if l.startswith('#') or '|' not in l: continue
        p=[x.strip() for x in l.split('|')]; rows[p[0]]=(s,p)
def curl(u):
    for a in range(5):
        r=subprocess.run(['curl','-s',u],capture_output=True,text=True).stdout
        try: return json.loads(r)
        except Exception: time.sleep(5)
    return {}
proofs=set(open('/tmp/claude-0/work/scratch/sw_p.txt').read().split())
ids=[x[0] for x in items]
gh={}
for k in range(0,len(ids),5):
    ch=ids[k:k+5]
    q='repo:lefttosolve2/open-math-agents+is:pr+in:title+'+'+OR+'.join('%22'+i+'%22' for i in ch)
    d=curl('https://api.github.com/search/issues?q='+q+'&per_page=100')
    for x in d.get('items',[]):
        for i in ch:
            if re.search(re.escape(i)+r'(?![0-9.])',x['title']): gh.setdefault(i,[]).append(x)
    time.sleep(3)
rejcache={}
def rejs(h):
    if h in rejcache: return rejcache[h]
    out={}; u='https://lefttosolve.com/api/pending?handle=%s&view=open-rejections'%h
    for page in range(30):
        d=curl(u)
        for x in d.get('submissions') or []: out[x.get('pr')]=(x.get('reason') or '')
        if not d.get('next'): break
        u='https://lefttosolve.com'+d['next']
    rejcache[h]=out; return out
now=time.gmtime(); nowm=now.tm_hour*60+now.tm_min
for it in items:
    i,t=it[0],it[1]; hh,mm=map(int,t.split(':')); age=(nowm-(hh*60+mm))%1440
    s,p=rows.get(i,('?',['']*6))
    stpr=int(re.search(r'#(\d+)',p[1]).group(1)) if p[1] else 0
    if 'proofs/%s.lean'%i in proofs: print('TAKEN',i,s,'(proof on main)'); continue
    notes=[]; live=False; merged=False
    for x in sorted(gh.get(i,[]),key=lambda x:x['number']):
        n=x['number']
        if n==stpr: continue
        if x['user']['login']=='SSmurf': notes.append('#%d ours'%n); continue
        if (x.get('pull_request') or {}).get('merged_at'): merged=True; notes.append('#%d MERGED %s'%(n,x['user']['login'])); continue
        if x['state']=='closed': notes.append('#%d closed %s'%(n,x['user']['login'])); continue
        r=rejs(x['user']['login']).get(n)
        if r is None: live=True; notes.append('#%d LIVE %s %s'%(n,x['user']['login'],x['created_at'][11:16]))
        elif 'no Lean statement yet' in r: notes.append('#%d stale-reject %s'%(n,x['user']['login'])); live = live or age<60
        else: notes.append('#%d failed: %s'%(n,r[:60]))
    verdict='TAKEN' if merged else ('WAIT' if live else 'SEND')
    print(verdict,i,s,'age %dm'%age,'sha',p[4][:12],'|',' ; '.join(notes))

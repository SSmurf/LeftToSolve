import json,subprocess,sys,time
# stale_auth.py handle...: how many of the author's open "no Lean statement yet" rejections have their statement on main already
st=set(l.strip()[len('statements/'):-5] for l in open('/tmp/claude-0/work/scratch/sw_s.txt') if l.startswith('statements/'))
pr=set(l.strip()[len('proofs/'):-5] for l in open('/tmp/claude-0/work/scratch/sw_p.txt') if l.startswith('proofs/'))
def curl(u):
    for a in range(5):
        r=subprocess.run(['curl','-s',u],capture_output=True,text=True).stdout
        try: return json.loads(r)
        except Exception: time.sleep(5)
    return {}
for h in sys.argv[1:]:
    u='https://lefttosolve.com/api/pending?handle=%s&view=open-rejections'%h; tot=0; stale=0; staleunproved=0; ex=[]
    for page in range(40):
        d=curl(u)
        for x in d.get('submissions') or []:
            if 'no Lean statement yet' in (x.get('reason') or ''):
                tot+=1
                if x['id'] in st:
                    stale+=1
                    if x['id'] not in pr: staleunproved+=1; ex.append((x['pr'],x['id'],x['at'][11:16]))
        if not d.get('next'): break
        u='https://lefttosolve.com'+d['next']
    print(h,'nostmt-rejections',tot,'stmt-now-on-main',stale,'of which unproved',staleunproved,ex[:6])

import json,subprocess,re,time,sys,collections
# stmt_states.py: site state of every manifest statement PR (from the author's newest-40 list; '?' if not listed)
rows=[]
for s in ('solver1','solver2','solver3'):
    for l in open('/mnt/project-files/lefttosolve/%s/send_at_merge.txt'%s):
        if l.startswith('#') or '|' not in l: continue
        p=[x.strip() for x in l.split('|')]
        m=re.match(r'#(\d+) \(([^,]+),',p[1])
        if m: rows.append((s,p[0],int(m.group(1)),m.group(2)))
def curl(u):
    for a in range(5):
        r=subprocess.run(['curl','-s',u],capture_output=True,text=True).stdout
        try: return json.loads(r)
        except Exception: time.sleep(5)
    return {}
st={}
for a in sorted(set(r[3] for r in rows)):
    d=curl('https://lefttosolve.com/api/pending?handle='+a)
    for x in d.get('submissions') or []: st[x.get('pr')]=x.get('state')+((' '+x.get('reason','')[:60]) if x.get('reason') else '')
    q=d.get('sentNow') or {}
    st[('q',a)]=q
c=collections.Counter()
for s,i,pr,a in sorted(rows,key=lambda r:r[2]):
    v=st.get(pr,'?'); c[(s,v.split(' ')[0])]+=1
    if len(sys.argv)>1 or not v.startswith(('sent','?')): print(s,i,'#%d'%pr,a,v)
for k in sorted(c): print(k,c[k])

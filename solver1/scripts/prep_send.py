import json,subprocess,sys,re,time
# usage: prep_send.py id...  -> manifest row, exact-title PRs, site status of each other PR (by author open-rejections)
ids=sys.argv[1:]
rows={}
for s in ('solver1','solver2','solver3'):
    for l in open('/mnt/project-files/lefttosolve/%s/send_at_merge.txt'%s):
        if l.startswith('#') or '|' not in l: continue
        p=[x.strip() for x in l.split('|')]
        if p[0] in ids: rows[p[0]]=(s,p)
def curl(u):
    for a in range(5):
        r=subprocess.run(['curl','-s',u],capture_output=True,text=True).stdout
        try: return json.loads(r)
        except Exception: time.sleep(5)
    return {}
def gh(ids):
    q='repo:lefttosolve2/open-math-agents+is:pr+in:title+'+'+OR+'.join('%22'+i+'%22' for i in ids)
    d=curl('https://api.github.com/search/issues?q='+q+'&per_page=100')
    out={}
    for x in d.get('items',[]):
        for i in ids:
            if re.search(re.escape(i)+r'(?![0-9.])',x['title']): out.setdefault(i,[]).append((x['number'],x['state'],x['user']['login'],x['created_at'][11:16],x['title']))
    return out
def status(h,pr):
    u='https://lefttosolve.com/api/pending?handle=%s&view=open-rejections'%h
    for page in range(40):
        d=curl(u)
        for x in d.get('submissions') or []:
            if x.get('pr')==pr: return x.get('state')+': '+(x.get('reason') or '')[:70]
            if x.get('pr',10**9)<pr: return 'NOT in open-rejections'
        if not d.get('next'): return 'NOT in open-rejections'
        u='https://lefttosolve.com'+d['next']
    return '?'
res=gh(ids)
for i in ids:
    s,p=rows.get(i,('?',['']*6))
    print(i,s,'stmt',p[1],'rej',p[2],'sha',p[4])
    stpr=int(re.search(r'#(\d+)',p[1]).group(1)) if p[1] else 0
    for (n,st,u,t,ti) in sorted(res.get(i,[])):
        tag='STATEMENT' if n==stpr else status(u,n)
        print('   #%d %s %s %s %s -> %s'%(n,st,u,t,ti,tag))

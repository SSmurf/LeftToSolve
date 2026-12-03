import json,subprocess,time,re,collections
old=json.load(open('/tmp/claude-0/rej2/rej.json'))
CUT='2026-11-30T02:55'
out={}
for a in old:
    url=f"https://lefttosolve.com/api/pending?handle={a}&view=open-rejections"; rows=[]; pages=0
    while url and pages<40:
        r=subprocess.run(['curl','-s','-m','40',url],capture_output=True,text=True).stdout
        try: d=json.loads(r)
        except Exception: print('ERR',a,r[:100],flush=True); break
        page=[]
        for k in d:
            if isinstance(d[k],list): page+=d[k]
        rows+=page
        nx=d.get('next'); url=('https://lefttosolve.com'+nx if nx and nx.startswith('/') else nx); pages+=1
        time.sleep(2.5)
        if page and all(x.get('at','')<CUT for x in page): break
    out[a]=rows; print(a,len(rows),pages,flush=True)
    json.dump(out,open('rej.json','w'))
main=set(subprocess.run('cd /home/user/shallow && timeout 120 git fetch -q --depth 1 origin main && git ls-tree --name-only FETCH_HEAD statements/',shell=True,capture_output=True,text=True).stdout.split())
main={m.split('/')[-1][:-5] for m in main}
print('main',len(main),flush=True)
good={x[0] for x in json.load(open('/tmp/claude-0/pend/good.json'))}
seen=set(json.load(open('/tmp/claude-0/pend2/new.json')))|set(json.load(open('/tmp/claude-0/pend3/new.json')))|set(json.load(open('/tmp/claude-0/pend4/new.json')))|set(json.load(open('/tmp/claude-0/pend6/new.json')))|set(json.load(open('/tmp/claude-0/pend7/new.json')))
def res(i):
    m=re.search(r'(\d+)$',i)
    return int(m.group(1))%3 if m else None
new={}; rejected=collections.defaultdict(list)
for a,rows in list(out.items())+list(old.items()):
    for x in rows:
        rejected[x['id']].append((x['pr'],a,x.get('reason','')))
for a,rows in out.items():
    for x in rows:
        if 'no Lean statement yet' in x.get('reason',''):
            i=x['id']
            if res(i)==1 and i not in main and i not in good and i not in seen and x['at']>=CUT:
                new.setdefault(i,[]).append((a,x['pr'],x['at']))
json.dump(new,open('new.json','w')); json.dump(rejected,open('rejected.json','w'))
print('NEW',len(new),collections.Counter(v[0][0] for v in new.values()).most_common(),flush=True)

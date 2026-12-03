import json,subprocess,sys,time,re,hashlib
st=set(l.strip()[len('statements/'):-5] for l in open('/tmp/claude-0/work/scratch/sw_s.txt') if l.startswith('statements/'))
known=set()
for f in ['/mnt/project-files/lefttosolve/solver1/send_at_merge.txt','/mnt/project-files/lefttosolve/solver2/send_at_merge.txt','/mnt/project-files/lefttosolve/solver3/send_at_merge.txt','/tmp/claude-0/work/scratch/sw_sent.txt','/mnt/project-files/lefttosolve/solver1/sent_at_merge_log.txt']:
    for l in open(f):
        for m in re.findall(r'\b((?:mo|mse|arxiv|opg|wp|oeis)-[\w.\-]+)',l): known.add(m.rstrip('.'))
def curl(u):
    for a in range(5):
        r=subprocess.run(['curl','-s',u],capture_output=True,text=True).stdout
        try: return json.loads(r)
        except Exception: time.sleep(5)
    return {}
def slice_of(i):
    m=re.search(r'(\d+)$',i.replace('.',''))
    if i.startswith('arxiv-'):
        m=re.search(r'\.(\d+)',i)
    if not m: return int(hashlib.sha1(i.encode()).hexdigest(),16)%3
    return int(m.group(1))%3
for h in sys.argv[1:]:
    u='https://lefttosolve.com/api/pending?handle=%s&view=open-rejections'%h; out=[]
    for page in range(40):
        d=curl(u)
        for x in d.get('submissions') or []:
            if 'no Lean statement yet' in (x.get('reason') or '') and x['id'] not in st:
                out.append((x['pr'],x['id'],x['at'][5:16],slice_of(x['id']),'KNOWN' if x['id'] in known else ''))
        if not d.get('next'): break
        u='https://lefttosolve.com'+d['next']
    print(h,len(out))
    for o in sorted(out): print('  ',o)

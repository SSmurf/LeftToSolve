import json,subprocess,time,re,sys
st=set(l.strip()[len('statements/'):-5] for l in open('/tmp/claude-0/work/scratch/sw_s.txt') if l.startswith('statements/'))
handles=sys.argv[1].split(',')
def sl(i):
    m=re.findall(r'\d+',i)
    return int(m[-1])%3 if m else None
agg={}
for h in handles:
    u='https://lefttosolve.com/api/pending?handle=%s&view=open-rejections'%h
    n=0
    for page in range(100):
        r=subprocess.run(['curl','-s',u],capture_output=True,text=True).stdout
        try: d=json.loads(r)
        except Exception: time.sleep(3); continue
        for x in d.get('submissions') or []:
            if 'no Lean statement yet' in (x.get('reason') or '') and x['id'] not in st:
                n+=1
                if sl(x['id'])==0 and re.match(r'(mo|mse|arxiv|opg|wp)-',x['id']):
                    agg.setdefault(x['id'],[]).append((h,x['pr'],x['at'][5:16]))
        if not d.get('next'): break
        u='https://lefttosolve.com'+d['next']
    print(h,n,file=sys.stderr)
json.dump(agg,open(sys.argv[2],'w'))
print(len(agg))

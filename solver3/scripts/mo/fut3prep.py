import json,hashlib,re,subprocess
from concurrent.futures import ThreadPoolExecutor
d=json.load(open('rej_new3.json'))
good=json.load(open('fut/good.json'))
def slot(i):
    m=re.search(r'(\d+)$',i)
    if m: return int(m.group(1))%3
    return int(hashlib.sha1(i.encode()).hexdigest()[0],16)%3
mine={}
import collections
reasons=collections.Counter()
for a,v in d.items():
    for s in v:
        reasons[(s.get('reason') or '')[:25]]+=1
        if True:
            i=s.get('id')
            if i and not i.startswith('erdos') and '.' not in i.replace('arxiv-','').replace('.','',1) and slot(i)==2 and i not in good:
                mine.setdefault(i,[]).append([s['pr'],a,(s.get('created_at') or s.get('at') or '')[5:16]])
print(len(mine), reasons.most_common(6))
def chk(i):
    r=subprocess.run(['curl','-s','-m','30','-o','/dev/null','-w','%{http_code}','https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/%s.lean'%i],capture_output=True,text=True).stdout.strip()
    return i,r
with ThreadPoolExecutor(4) as ex: main=dict(ex.map(chk,mine))
print(collections.Counter(main.values()))
mine={i:v for i,v in mine.items() if main[i]=='404'}
json.dump({'mine':mine,'main':main},open('fut3/new_mine.json','w'))
print(len(mine))

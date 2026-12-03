import json,hashlib,re,collections
d=json.load(open('rej_new9.json'))
good=json.load(open('fut/good.json'))
seen=set(good)
for f in ['fut3/new_mine.json','fut4/new_mine.json','fut5/new_mine.json','fut6/new_mine.json','fut7/new_mine.json','futS/new_mine.json','fut8/new_mine.json']:
    seen|=set(json.load(open(f))['mine'])
main=set(open('main_ids_now.txt').read().split())
def slot(i):
    m=re.search(r'(\d+)$',i)
    if m: return int(m.group(1))%3
    return int(hashlib.sha1(i.encode()).hexdigest()[0],16)%3
mine={}
reasons=collections.Counter()
for a,v in d.items():
    for s in v:
        reasons[(s.get('reason') or '')[:25]]+=1
        i=s.get('id')
        if i and not i.startswith('erdos') and '.' not in i.replace('arxiv-','').replace('.','',1) and slot(i)==2 and i not in seen and i not in main:
            mine.setdefault(i,[]).append([s['pr'],a,(s.get('created_at') or s.get('at') or '')[5:16]])
print(len(mine), reasons.most_common(6))
json.dump({'mine':mine},open('fut9/new_mine.json','w'))

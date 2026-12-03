import json,re,sys
def cls(i):
    m=re.search(r'(\d+)$',i); return int(m.group(1))%3 if m else None
free=[];mine=0
for l in open('scan.jsonl'):
    d=json.loads(l)
    for i in d['ids']:
        if cls(i)!=2: continue
        mine+=1
        its=[x for x in d['items'] if re.search(r'(^|[^\w.-])'+re.escape(i)+r'($|[^\w.-]|\.R)',x[3])]
        red=[x for x in its if re.search(re.escape(i)+r'\.R\d',x[3])]
        ex=[x for x in its if x not in red]
        op=[x for x in ex if x[1]=='open']
        mg=[x for x in ex if x[5]]
        if not op and len(mg)<=1: free.append((i,len(red),[(x[0],x[2],x[4][:10]) for x in ex][:3]))
json.dump(free,open('free_mine.json','w'))
print(mine,len(free))

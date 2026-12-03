import re,hashlib,sys
def res(i):
    m=re.match(r'arxiv-\d{4}\.(\d+)',i)
    if m: return int(m.group(1))%3
    ns=re.findall(r'\d+',i)
    if ns: return int(ns[-1])%3
    return int(hashlib.sha1(i.encode()).hexdigest()[0],16)%3
st=[l.strip() for l in open('st_fresh.txt') if l.strip()]
pr={l.strip() for l in open('pr_fresh.txt')}
mine=[i for i in st if not i.startswith('oeis-') and i not in pr and res(i)==1 and i!='README']
old={l.strip() for l in open('mine.txt')}|{l.strip() for l in open('new_mine.txt')}
open('mine_fresh.txt','w').write('\n'.join(mine)+'\n')
new=[i for i in mine if i not in old]
open('mine_new2.txt','w').write('\n'.join(new)+'\n')
print(len(mine),len(new)); print(new[:80])
gone=[i for i in old if i in pr]
print('proved since',len(gone))

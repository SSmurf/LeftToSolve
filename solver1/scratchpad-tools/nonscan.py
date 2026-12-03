import json,collections,hashlib,re,sys
d=json.load(open(sys.argv[1]))
upd=set('marcusbuffett xor2k timlantin max-otc Andyi955 caa1982 MattGaiser ceejcake yhay81 dogaozden SulkBash harryxo sobrien032'.split())
non=set('Genbox ChaloupeMusic qdrs zarnab222-dev DanielZagaynov'.split())
S='/tmp/claude-0/work/scratch/'
st=set(l.strip()[len('statements/'):-5] for l in open(S+'sw_s.txt') if l.startswith('statements/'))
pr=set(l.strip()[len('proofs/'):-5] for l in open(S+'sw_p.txt') if l.startswith('proofs/'))
M={}
for s in (1,2,3):
  for l in open('/mnt/project-files/lefttosolve/solver%d/send_at_merge.txt'%s):
    if '|' in l: M[l.split('|')[0].strip()]=s
def res(i):
  if i.startswith('arxiv-'): return int(i.split('.')[-1])%3
  m=re.findall(r'\d+',i)
  if i.startswith(('mo-','mse-')): return int(m[-1])%3
  return int(hashlib.sha1(i.encode()).hexdigest(),16)%3
g=collections.defaultdict(list)
for x in d:
  t=x[5]
  if re.fullmatch(r'(mo|mse)-\d+|arxiv-\d{4}\.\d{4,5}|(opg|wp)-[a-z0-9\-]+',t): g[t].append(x)
rows=[]
for i,prs in g.items():
  prs=sorted(prs)
  if i in pr: continue
  authors=[p[2] for p in prs[1:]]
  if not authors: k='solo'
  elif all(a in non for a in authors): k='non'
  elif any(a in upd for a in authors): k='upd'
  else: k='unk'
  rows.append((prs[0][0],i,res(i),k,authors,M.get(i),i in st))
c=collections.Counter((r[2],r[3]) for r in rows); print(sorted(c.items()))
want=sys.argv[2].split(',') if len(sys.argv)>2 else ['non']
for r in sorted(rows):
  if r[3] in want and r[5] is None: print(r)

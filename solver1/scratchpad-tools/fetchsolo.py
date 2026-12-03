import json,collections,hashlib,re,sys,subprocess,os
S='/tmp/claude-0/work/scratch/'
d=[]
for f in sys.argv[1].split(','): d+=json.load(open(S+f))
slice_=int(sys.argv[2]); outdir=sys.argv[3]
upd=set('marcusbuffett xor2k timlantin max-otc Andyi955 caa1982 MattGaiser ceejcake yhay81 dogaozden SulkBash harryxo sobrien032 zarnab222-dev'.split())
non=set('Genbox ChaloupeMusic qdrs DanielZagaynov'.split())
st=set(l.strip()[len('statements/'):-5] for l in open(S+'sw_s.txt') if l.startswith('statements/'))
pr=set(l.strip()[len('proofs/'):-5] for l in open(S+'sw_p.txt') if l.startswith('proofs/'))
M=set()
for s in (1,2,3):
  for l in open('/mnt/project-files/lefttosolve/solver%d/send_at_merge.txt'%s):
    if '|' in l: M.add(l.split('|')[0].strip())
def res(i):
  if i.startswith('arxiv-'): return int(i.split('.')[-1])%3
  m=re.findall(r'\d+',i)
  if i.startswith(('mo-','mse-')): return int(m[-1])%3
  return int(hashlib.sha1(i.encode()).hexdigest(),16)%3
g=collections.defaultdict(dict)
for x in d:
  t=x[5]
  if re.fullmatch(r'(mo|mse)-\d+|arxiv-\d{4}\.\d{4,5}|(opg|wp)-[a-z0-9\-]+',t): g[t][x[0]]=x
os.makedirs(outdir,exist_ok=True)
pool='/tmp/claude-0/work/pool/'
seen=set()
for dd in os.listdir(pool):
  if os.path.isdir(pool+dd) and dd!=os.path.basename(outdir.rstrip('/')):
    for f in os.listdir(pool+dd):
      if f.endswith('.lean'): seen.add(f[:-5])
out=[]
for i,prsd in g.items():
  if res(i)!=slice_ or i in pr or i in M or i in seen: continue
  prs=sorted(prsd.values())
  authors=[p[2] for p in prs[1:]]
  if authors and not all(a in non for a in authors): continue
  if prs[0][1]!='open' and i not in st: continue
  r=subprocess.run(['curl','-s','https://lefttosolve.com/api/problems/'+i],capture_output=True,text=True).stdout
  try: pj=json.loads(r)
  except Exception: pj={}
  if 'id' not in pj or pj.get('solution'): 
    continue
  src='main' if i in st else 'refs/pull/%d/head'%prs[0][0]
  txt=subprocess.run(['curl','-s','https://raw.githubusercontent.com/lefttosolve2/open-math-agents/%s/statements/%s.lean'%(src,i)],capture_output=True,text=True).stdout
  if 'namespace' not in txt: continue
  open(outdir+'/'+i+'.lean','w').write(txt); open(outdir+'/'+i+'.pr','w').write('%d\n'%prs[0][0])
  out.append((prs[0][0],i,len(txt),authors,'MAIN' if i in st else '',pj.get('title','')[:60]))
for o in sorted(out): print(o)

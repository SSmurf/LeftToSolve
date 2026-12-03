# fetchsolo2.py <win files comma> <slice> <outdir> : clean solo statements (no other PR mentioning the id anywhere)
import json,collections,hashlib,re,sys,subprocess,os,time
S='/tmp/claude-0/work/scratch/'
d=[]
for f in sys.argv[1].split(','): d+=json.load(open(S+f))
slice_=int(sys.argv[2]); outdir=sys.argv[3]; maxpr=int(sys.argv[4]) if len(sys.argv)>4 else 10**9
st=set(l.strip()[len('statements/'):-5] for l in open(S+'sw_s.txt') if l.startswith('statements/'))
pr=set(l.strip()[len('proofs/'):-5] for l in open(S+'sw_p.txt') if l.startswith('proofs/'))
M=set()
for s in (1,2,3):
  for l in open('/mnt/project-files/lefttosolve/solver%d/send_at_merge.txt'%s):
    if '|' in l: M.add(l.split('|')[0].strip())
RX=r'(?<![A-Za-z0-9])((?:mo|mse)-\d+|oeis-a\d{6}|arxiv-\d{4}\.\d{4,5}|(?:opg|wp)-[a-z0-9\-]+[a-z0-9])(?![0-9.])'
def res(i):
  if i.startswith('arxiv-'): return int(i.split('.')[-1])%3
  m=re.findall(r'\d+',i)
  if i.startswith(('mo-','mse-','oeis-')): return int(m[-1])%3
  return int(hashlib.sha1(i.encode()).hexdigest(),16)%3
g=collections.defaultdict(dict)
for x in d:
  for i in set(re.findall(RX,x[5])): g[i][x[0]]=x
pool='/tmp/claude-0/work/pool/'
seen=set()
for dd in os.listdir(pool):
  if os.path.isdir(pool+dd) and dd!=os.path.basename(outdir.rstrip('/')):
    for f in os.listdir(pool+dd):
      if f.endswith('.lean'): seen.add(f[:-5])
cand=[]
for i,pd in g.items():
  if res(i)!=slice_ or i in pr or i in st or i in M or i in seen: continue
  prs=sorted(pd.values())
  if prs[0][1]!='open': continue
  if len(prs)>1 or prs[0][0]>maxpr: continue
  cand.append((prs[0][0],i,prs[0][2]))
print('window-solo candidates',len(cand),file=sys.stderr)
# site check
c2=[]
for n,i,a in sorted(cand):
  r=subprocess.run(['curl','-s','https://lefttosolve.com/api/problems/'+i],capture_output=True,text=True).stdout
  try: pj=json.loads(r)
  except Exception: pj={}
  if 'id' in pj and not pj.get('solution'): c2.append((n,i,a,pj.get('title','')[:60]))
print('site-known',len(c2),file=sys.stderr)
# OR search for any other PR mentioning the id
def search(q):
  for a in range(6):
    r=subprocess.run(['curl','-s','https://api.github.com/search/issues?q='+q+'&per_page=100'],capture_output=True,text=True).stdout
    try:
      j=json.loads(r)
      if 'items' in j: return j['items']
    except Exception: pass
    time.sleep(15)
  return None
clean=[]
for k in range(0,len(c2),5):
  chunk=c2[k:k+5]
  q='repo:lefttosolve2/open-math-agents+is:pr+in:title+'+'+OR+'.join('%22'+c[1]+'%22' for c in chunk)
  items=search(q); time.sleep(7)
  if items is None: print('search failed',[c[1] for c in chunk],file=sys.stderr); continue
  for n,i,a,t in chunk:
    others=[x['number'] for x in items if re.search(re.escape(i)+r'(?![0-9.])',x['title']) and x['number']!=n]
    if not others: clean.append((n,i,a,t))
    else: print('rival',i,others,file=sys.stderr)
os.makedirs(outdir,exist_ok=True)
for n,i,a,t in clean:
  txt=subprocess.run(['curl','-s','https://raw.githubusercontent.com/lefttosolve2/open-math-agents/refs/pull/%d/head/statements/%s.lean'%(n,i)],capture_output=True,text=True).stdout
  if 'namespace' not in txt: continue
  open(outdir+'/'+i+'.lean','w').write(txt); open(outdir+'/'+i+'.pr','w').write('%d\n'%n)
  print(n,i,a,len(txt),t)

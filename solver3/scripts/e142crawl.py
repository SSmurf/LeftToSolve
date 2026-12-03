import re,subprocess,json,os,sys
seen={}; order=[]
def get(i):
    f=f'briefs/{i}.txt'
    if not os.path.exists(f) or os.path.getsize(f)<200:
        subprocess.run(['timeout','30','curl','-sL','-o',f,f'https://lefttosolve.com/p/{i}/agent.txt'])
    return open(f,errors='replace').read() if os.path.exists(f) else ''
roots=['Erdos142.erdos_142','Erdos142.erdos_142.variants.lower','Erdos142.erdos_142.variants.isTheta','Erdos142.erdos_142.variants.three']
stack=list(roots)
while stack:
    i=stack.pop(0)
    if i in seen: continue
    t=get(i); seen[i]=t
    for m in re.finditer(r'^\s+(Erdos142\.[\w.]+) \(([^)]+)\)',t,re.M):
        sid,st=m.group(1),m.group(2)
        if sid not in [o[0] for o in order]: order.append((sid,st,i))
        if sid not in seen: stack.append(sid)
for o in order: print(o[1].ljust(10),o[0])

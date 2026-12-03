import re,sys,json,os
c=json.load(open('cands.json'))
c=[x for x in c if len(x[1])>=1]
c.sort(key=lambda x:x[1][0][0])
a,b=int(sys.argv[1]),int(sys.argv[2]); W=int(sys.argv[3])
for i,others,rej in c[a:b]:
    p=f'st/{i}.lean'
    if not os.path.exists(p): print(i,'NOFILE'); continue
    s=open(p).read()
    k=s.rfind('theorem main'); e=s.find(':= by',k)
    if e<0: e=s.find(':=',k)
    th=re.sub(r'\s+',' ',s[k+13:e if e>0 else k+800])
    nd=len(re.findall(r'^(noncomputable )?(def|abbrev|structure|inductive|class)\b',s,re.M))
    print(f'{i} #{others[0][0]} {others[0][2][11:16]} n={len(others)} [{len(s)},{nd}d] {th[:W]}')

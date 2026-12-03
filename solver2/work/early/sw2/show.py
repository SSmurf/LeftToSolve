import re,sys
ids=[l.strip() for l in open(sys.argv[1]) if l.strip()][int(sys.argv[2]):int(sys.argv[3])]
W=int(sys.argv[4]) if len(sys.argv)>4 else 300
for i in ids:
    s=open(f'/home/user/full/statements/{i}.lean').read()
    k=s.rfind('theorem main'); e=s.find(':= by',k)
    th=re.sub(r'\s+',' ',s[k+13:e if e>0 else k+800])
    nd=len(re.findall(r'^(noncomputable )?(def|abbrev|structure|inductive|class)\b',s,re.M))
    print(f'{i} [{len(s)},{nd}d] {th[:W]}')

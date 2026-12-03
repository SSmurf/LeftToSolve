import json,re,sys
o=json.load(open('futS/order.json'))
a,b=int(sys.argv[1]),int(sys.argv[2])
for npr,i,u,at,rej in o[a:b]:
    s=open('fut/g/%s.lean'%i).read()
    s=re.sub(r'/-!.*?-/','',s,flags=re.S)
    s=re.sub(r'\n\s*\n+','\n',s)
    s=s.replace('import Mathlib\n','')
    print('=====',i,npr,u,at,len(s)); print(s[-560:])

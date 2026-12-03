import sys,re
for i in sys.argv[1:]:
    s=open('/tmp/claude-0/s3/mo/fut/g/'+i+'.lean').read()
    s=re.sub(r'/-!.*?-/','',s,flags=re.S)
    s=re.sub(r'/--.*?-/','',s,flags=re.S)
    s=re.sub(r'\n\s*\n','\n',s)
    s=s.replace('import Mathlib\n','')
    print('=== '+i); print(s.strip())

import subprocess,sys,re
for id in sys.argv[1:]:
    s=subprocess.run(["git","show","FETCH_HEAD:statements/%s.lean"%id],capture_output=True,text=True).stdout
    m=re.search(r'^# (.*)$',s,re.M); title=m.group(1) if m else ''
    i=s.rfind('theorem main')
    body=s[i:].split(':= by')[0] if i>=0 else '??'
    ndef=len(re.findall(r'^(noncomputable )?(def|abbrev|structure|inductive|instance)',s,re.M))
    print("### %s | %s | defs=%d size=%d\n%s"%(id,title[:90],ndef,len(s),re.sub(r'\s+',' ',body)[:700]))

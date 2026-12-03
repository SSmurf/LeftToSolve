import json,subprocess,sys,time
out=sys.argv[1]
for i in sys.argv[2:]:
    q='repo:lefttosolve2/open-math-agents+is:pr+%22'+i+'%22'
    for a in range(4):
        r=subprocess.run(['curl','-s','https://api.github.com/search/issues?q='+q+'&per_page=50'],capture_output=True,text=True).stdout
        try:
            d=json.loads(r)
            if 'items' in d: break
        except Exception: pass
        time.sleep(20)
    prs=sorted((x['number'],x['state'],x['user']['login'],x['created_at'][5:16],x['updated_at'][5:16],x['title'][:50]) for x in d.get('items',[]))
    print(i)
    got=None
    for p in prs:
        print('   ',p)
        if got is None:
            u='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/refs/pull/%d/head/statements/%s.lean'%(p[0],i)
            txt=subprocess.run(['curl','-s','-w','\n%{http_code}',u],capture_output=True,text=True).stdout
            body,code=txt.rsplit('\n',1)
            if code=='200' and 'theorem main' in body:
                got=p[0]; open('%s/%s.lean'%(out,i),'w').write(body); open('%s/%s.pr'%(out,i),'w').write('%d\n'%p[0])
    print('   statement PR:',got)
    time.sleep(7)

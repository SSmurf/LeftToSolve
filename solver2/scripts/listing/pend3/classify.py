import json,subprocess,time,os
rejected=json.load(open('rejected.json'))
def code(n,kind,i):
    u=f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/refs/pull/{n}/head/{kind}/{i}.lean"
    for _ in range(3):
        r=subprocess.run(['curl','-s','-o','/dev/null','-w','%{http_code}','-m','20',u],capture_output=True,text=True).stdout.strip()
        if r in ('200','404'): return r
        time.sleep(3)
    return r
try: cl=json.load(open('class.json'))
except Exception: cl={}
while True:
    found=json.load(open('found.json')) if os.path.exists('found.json') else {}
    todo=[i for i in found if i not in cl]
    for i in todo:
        rej={x[0]:x[2] for x in rejected.get(i,[])}
        st=[];pr=[]
        for n,login,cr,title in found[i]:
            s=code(n,'statements',i); p=code(n,'proofs',i)
            if s=='200' and p!='200': st.append((n,login,cr,rej.get(n)))
            elif p=='200': pr.append((n,login,cr,rej.get(n),s))
        cl[i]={'st':st,'pr':pr}
        json.dump(cl,open('class.json','w'))
        print(i,st,pr,flush=True)
    done=os.path.exists('search.log') and 'ALLDONE' in open('search.log').read()
    if done and not [i for i in found if i not in cl]: break
    time.sleep(20)
print('ALLDONE',flush=True)

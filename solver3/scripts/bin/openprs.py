import json,subprocess,sys,time,datetime
OUT=sys.argv[1]
def q(query,page):
    for attempt in range(6):
        r=subprocess.run(["gh","api","-X","GET","search/issues","-f","q="+query,"-f","per_page=100","-f","page=%d"%page,"-f","sort=created","-f","order=asc"],capture_output=True,text=True,timeout=60)
        try:
            d=json.loads(r.stdout)
            if "items" in d: return d
        except Exception: pass
        time.sleep(20*(attempt+1))
    raise SystemExit("search failed: "+r.stdout[:300]+r.stderr[:300])
fmt="%Y-%m-%dT%H:%M:%SZ"
def run(a,b,out):
    query="repo:lefttosolve2/open-math-agents is:pr is:open created:%s..%s"%(a.strftime(fmt),b.strftime(fmt))
    d=q(query,1); time.sleep(4.5)
    n=d["total_count"]
    if n>1000 and (b-a).total_seconds()>120:
        mid=a+(b-a)/2
        mid=mid.replace(microsecond=0)
        run(a,mid,out); run(mid+datetime.timedelta(seconds=1),b,out); return
    items=d["items"]; page=1
    while len(items)<min(n,1000):
        page+=1; d=q(query,page); time.sleep(4.5)
        if not d["items"]: break
        items+=d["items"]
    for i in items:
        out.write("%d\t%s\t%s\t%s\n"%(i["number"],i["created_at"],i["user"]["login"],i["title"].replace("\t"," ")))
    out.flush()
    print(a,b,n,len(items),flush=True)
a=datetime.datetime(2026,10,1); b=datetime.datetime(2026,11,28,17,50)
with open(OUT,"w") as out: run(a,b,out)
print("DONE")

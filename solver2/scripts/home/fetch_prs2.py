import json,subprocess,time,datetime,sys,urllib.parse
def q(query,page):
    url="https://api.github.com/search/issues?q=%s&per_page=100&page=%d&sort=created&order=asc"%(urllib.parse.quote(query,safe=":+.").replace("%20","+"),page)
    for attempt in range(6):
        out=subprocess.run(["curl","-sS","-m","40",url],capture_output=True,text=True).stdout
        try:
            d=json.loads(out)
        except Exception:
            time.sleep(5); continue
        if "items" in d: return d
        if d.get("status")=="422": return {"items":[],"total_count":0}
        time.sleep(20)
    raise SystemExit("fail "+out[:300])
titles={}
def window(a,b):
    qs="repo:lefttosolve2/open-math-agents is:pr is:open created:%s..%s"%(a.strftime("%Y-%m-%dT%H:%M:%SZ"),b.strftime("%Y-%m-%dT%H:%M:%SZ"))
    d=q(qs.replace(" ","+"),1); time.sleep(2.1)
    n=d["total_count"]
    if n>800 and (b-a).total_seconds()>120:
        m=a+(b-a)/2
        window(a,m); window(m+datetime.timedelta(seconds=1),b); return
    items=d["items"]; page=1
    while len(items)<min(n,1000):
        page+=1
        if page>10: break
        d=q(qs.replace(" ","+"),page); time.sleep(2.1)
        if not d["items"]: break
        items+=d["items"]
    for p in items: titles.setdefault(p["title"].strip(),[]).append((p["number"],p["user"]["login"],p["created_at"]))
    print(a,b,n,len(items),flush=True)
start=datetime.datetime(2026,11,20); end=datetime.datetime(2026,11,28,19,25)
t=start
window(start, datetime.datetime(2026,11,27))
t=datetime.datetime(2026,11,27,0,0,1)
while t<end:
    window(t,min(end,t+datetime.timedelta(hours=3))); t+=datetime.timedelta(hours=3,seconds=1)
json.dump(titles,open(".oma/openprs2.json","w"))
print(len(titles),"titles",sum(len(v) for v in titles.values()),"PRs")

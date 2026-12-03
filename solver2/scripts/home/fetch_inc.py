import json,subprocess,time,datetime,sys,urllib.parse
def q(query,page):
    url="https://api.github.com/search/issues?q=%s&per_page=100&page=%d&sort=created&order=asc"%(urllib.parse.quote(query,safe=":+.").replace("%20","+"),page)
    for attempt in range(6):
        out=subprocess.run(["curl","-sS","-m","40",url],capture_output=True,text=True).stdout
        try: d=json.loads(out)
        except Exception: time.sleep(5); continue
        if "items" in d: return d
        time.sleep(20)
    raise SystemExit("fail "+out[:300])
titles=json.load(open(".oma/openprs2.json"))
seen={p[0] for v in titles.values() for p in v}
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
    for p in items:
        if p["number"] not in seen:
            seen.add(p["number"]); titles.setdefault(p["title"].strip(),[]).append((p["number"],p["user"]["login"],p["created_at"]))
    print(a,b,n,len(items),flush=True)
a=datetime.datetime.strptime(sys.argv[1],"%Y-%m-%dT%H:%M"); b=datetime.datetime.utcnow()
window(a,b)
json.dump(titles,open(".oma/openprs3.json","w"))
print(len(titles),"titles",sum(len(v) for v in titles.values()),"PRs")

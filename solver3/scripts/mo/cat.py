import subprocess,json,time
out=open('unformalized.jsonl','a')
off=sum(1 for _ in open('unformalized.jsonl'));tot=None
while tot is None or off<tot:
    r=subprocess.run(["curl","-s","-m","90","https://lefttosolve.com/api/problems?kind=unformalized&limit=200&offset=%d"%off],capture_output=True,text=True).stdout
    try:
        d=json.loads(r); tot=d['total']; its=d['items']
    except Exception: time.sleep(10); continue
    for x in its: out.write(json.dumps(x)+"\n")
    out.flush(); off+=200; time.sleep(0.5)
print("done",off,tot)

import json,subprocess,time
def curl(u):
    for a in range(5):
        r=subprocess.run(['curl','-s',u],capture_output=True,text=True).stdout
        try: return json.loads(r)
        except Exception: time.sleep(5)
    return {}
def status(h,pr):
    u='https://lefttosolve.com/api/pending?handle=%s&view=open-rejections'%h
    for page in range(60):
        d=curl(u)
        for x in d.get('submissions') or []:
            if x.get('pr')==pr: return x.get('state')+': '+(x.get('reason') or '')[:90]
            if x.get('pr',10**9)<pr: return 'NOT in open-rejections'
        if not d.get('next'): return 'NOT in open-rejections'
        u='https://lefttosolve.com'+d['next']
    return '?'
for h,pr in [('simondev-yt-bot',127990),('cogitoergo-sum',133200),('b-ionut-r',92774),('Value-DD',128153),('rgoldman73-dev',93173),('matheusjunior',133096),('kaitsbox37-pixel',128324),('bdolan02',127348),('kaitsbox37-pixel',128862)]:
    print(h,pr,status(h,pr))

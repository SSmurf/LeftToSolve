# find_stmt.py: for ids with non-updater early rejections and a statement not yet on main, find the pending statement PR
import json,subprocess,sys,re,time,os
st=set(l.strip()[len('statements/'):-5] for l in open('/tmp/claude-0/work/scratch/sw_s.txt') if l.startswith('statements/'))
staged=set(l.strip() for l in open('/tmp/claude-0/work/scratch/staged_all.txt'))
rej=json.load(open('/tmp/claude-0/work/scratch/nonupd_rej.json'))
ids=sorted(i for i in rej if i not in st and i not in staged)
def curl(u):
    for a in range(5):
        r=subprocess.run(['curl','-s',u],capture_output=True,text=True).stdout
        try:
            d=json.loads(r)
            if 'items' in d: return d
        except Exception: pass
        time.sleep(15)
    return {}
res={}
for k in range(0,len(ids),5):
    grp=ids[k:k+5]
    q='repo:lefttosolve2/open-math-agents+is:pr+in:title+'+'+OR+'.join('%22'+i+'%22' for i in grp)
    d=curl('https://api.github.com/search/issues?q='+q+'&per_page=100')
    for x in d.get('items',[]):
        for i in grp:
            if re.search(re.escape(i)+r'(?![0-9.])',x['title']):
                res.setdefault(i,[]).append((x['number'],x['state'],x['user']['login'],x['created_at'][5:16],x['title'][:60]))
    time.sleep(6.5)
json.dump(res,open('/tmp/claude-0/work/scratch/nonupd_prs.json','w'))
print('searched',len(ids))

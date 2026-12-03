import json
good={g[0]:g for g in json.load(open('good.json'))}
c={x[0]:x for x in json.load(open('cands.json'))}
lines=['# solver 2: proofs to send the moment the statement merges. Columns: id | statement PR (author, created UTC) | rejected early proof PRs | bytes | sha256 | file',
       '# every file passed tools/check.sh locally against the statement text taken from the statement PR head']
for l in open('staged.txt'):
    _,i,b,h=l.split()
    if i not in good:
        ids5=json.load(open('/tmp/claude-0/pend5/ids.json')); f5=json.load(open('/tmp/claude-0/pend5/found.json'))
        n,login,cr,t=ids5[i][0]
        stn={x[0] for x in ids5[i]}
        good[i]=[i,n,login,cr]
        c[i]=[i,None,[r[0] for r in f5.get(i,[]) if r[0] not in stn and r[4]=='open']]
    g=good[i]
    lines.append(f"{i} | #{g[1]} ({g[2]}, {g[3][11:16]}) | {','.join('#'+str(r) for r in c[i][2])} | {b} | {h} | /mnt/project-files/lefttosolve/solver2/{i}.lean")
open('/mnt/project-files/lefttosolve/solver2/send_at_merge.txt','w').write('\n'.join(lines)+'\n')
print('\n'.join(lines))

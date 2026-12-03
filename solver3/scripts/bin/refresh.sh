#!/usr/bin/env bash
# Refresh upstream main + the index of open PRs (by head commit subject). Writes /tmp/claude-0/s3/claimed.json
set -uo pipefail
S=/tmp/claude-0/s3
cd $S/oma && timeout 120 git pull -q origin main 2>&1 | tail -1
timeout 120 git ls-remote origin 'refs/pull/*' > .oma/pullrefs.txt
cd $S/prmeta
grep '/merge$' ../oma/.oma/pullrefs.txt | sed -E 's#.*refs/pull/([0-9]+)/merge#\1#' | sort -n > open_nums.txt
git for-each-ref --format='%(refname:lstrip=2)' refs/pr | sort -n > have.txt
comm -23 <(sort open_nums.txt) <(sort have.txt) | awk '{print "+refs/pull/"$1"/head:refs/pr/"$1}' > new_refspecs.txt
[ -s new_refspecs.txt ] && timeout 600 git fetch -q --filter=tree:0 --depth=1 --no-tags origin --stdin < new_refspecs.txt 2>&1 | tail -2
git for-each-ref --format='%(refname:lstrip=2)%09%(authorname)%09%(contents:subject)' refs/pr > heads_all.tsv
python3 -I - <<'PY'
import re,json,collections
S="/tmp/claude-0/s3"
openn=set(open(S+"/prmeta/open_nums.txt").read().split())
claimed=collections.defaultdict(list); n=0
for l in open(S+"/prmeta/heads_all.tsv"):
    r=l.rstrip("\n").split("\t")+["",""]
    num,author,subj=r[0],r[1],r[2]
    if num not in openn: continue
    n+=1
    ids=set()
    for m in re.finditer(r"oeis-a\d+[A-Za-z0-9.\-]*|mo-\d+[A-Za-z0-9.\-]*|mse-\d+[A-Za-z0-9.\-]*|(?:opg|wp|wpc|arxiv|erdos|aist|itp|burdzy)-[A-Za-z0-9.\-]+|[A-Z][A-Za-z0-9]+\.[A-Za-z0-9_.«»]+",subj): ids.add(m.group(0).rstrip("."))
    for m in re.finditer(r"\bA(\d{6})\b",subj): ids.add("oeis-a"+m.group(1))
    for i in ids: claimed[i].append((num,author,subj[:60]))
json.dump(claimed,open(S+"/claimed.json","w"))
print("open PRs",n,"ids claimed",len(claimed))
PY
cp $S/claimed.json /mnt/project-files/lefttosolve/open_pr_claims.json
cp $S/prmeta/heads_all.tsv /mnt/project-files/lefttosolve/open_pr_heads.tsv

#!/bin/bash
# s3full.sh <id> <sha256> [src]: stage solver 3's proof (lint, push) and run the official check.sh on it
id=$1; sha=$2; src=${3:-/mnt/project-files/lefttosolve/solver3/$id.proof.lean}
/tmp/claude-0/work/scratch/s3proof.sh $id $sha $src 2>&1 | tail -2
U=/tmp/claude-0/work/open-math-agents; cd $U && cp /home/user/LeftToSolve/proofs/$id.lean proofs/$id.lean && . /tmp/claude-0/work/env.sh && OMA_FC=$PWD/.oma/formal-conjectures timeout 1800 tools/check.sh proofs/$id.lean /tmp/claude-0/work/scratch/out_$id.json > /tmp/claude-0/work/scratch/check_$id.log 2>&1
python3 -I -c "
import json; d=json.load(open('/tmp/claude-0/work/scratch/out_$id.json')); print('$id check:',d.get('ok'),d.get('verdict'),d.get('reason'))"
rm -f proofs/$id.lean; cd /home/user/LeftToSolve && git log --oneline -1

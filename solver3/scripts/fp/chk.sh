#!/bin/bash
# chk.sh <id> : full check.sh and stage on success
id="$1"; R=/home/user/lefttosolve2/open-math-agents
cd $R && export PATH=$HOME/.elan/bin:$PATH ELAN_NO_OVERRIDE_NOTICE=1
cp /tmp/claude-0/s3/fp/$id.lean proofs/$id.lean
OMA_FC=$PWD/.oma/formal-conjectures timeout 1200 tools/check.sh proofs/$id.lean /tmp/claude-0/s3/fp/$id.json >/dev/null 2>&1
python3 -c "
import json,sys
d=json.load(open('/tmp/claude-0/s3/fp/$id.json')); print(d.get('verdict'),'|',d.get('reason'),'|',d.get('polarity'),'|',(d.get('log') or '')[-300:])
sys.exit(0 if d.get('verdict')=='accepted' else 1)" && cp /tmp/claude-0/s3/fp/$id.lean /mnt/project-files/lefttosolve/solver3/$id.proof.lean && echo staged

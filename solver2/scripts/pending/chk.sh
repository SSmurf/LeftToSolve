#!/bin/bash
# chk.sh <id> : official check of proofs/<id>.lean
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/open-math-agents; OMA_FC=$PWD/.oma/formal-conjectures tools/check.sh proofs/$1.lean /tmp/claude-0/pend/w/$1.json; python3 -c "
import json;d=json.load(open('/tmp/claude-0/pend/w/$1.json'));print(d.get('verdict'),d.get('reason'),d.get('axioms'),(d.get('log') or '')[-600:])"

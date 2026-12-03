#!/bin/bash
# lean.sh <id> : compile /tmp/claude-0/s3/fp/<id>.lean
cd /home/user/lefttosolve2/open-math-agents/.oma/formal-conjectures && export PATH=$HOME/.elan/bin:$PATH ELAN_NO_OVERRIDE_NOTICE=1 && timeout 900 lake env lean /tmp/claude-0/s3/fp/$1.lean 2>&1 | head -${2:-60}

#!/bin/bash
# prep.sh <id> : install pending statement into the check env and build its module
id=$1; m=$(echo "$id" | sed 's/[^A-Za-z0-9]/_/g')
export PATH=$HOME/.elan/bin:$PATH
cp /tmp/claude-0/pend/st/$id.lean /home/user/open-math-agents/statements/$id.lean
cp /tmp/claude-0/pend/st/$id.lean /home/user/open-math-agents/.oma/formal-conjectures/OMAStatements/S_$m.lean
cd /home/user/open-math-agents/.oma/formal-conjectures && lake build OMAStatements.S_$m 2>&1 | tail -3

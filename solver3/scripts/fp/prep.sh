#!/bin/bash
# prep.sh <id> : install pending statement locally and build its module
id="$1"; R=/home/user/lefttosolve2/open-math-agents
mod="S_$(echo "$id" | sed 's/[^A-Za-z0-9]/_/g')"
cp /tmp/claude-0/s3/mo/fut/g/$id.lean $R/statements/$id.lean
cp /tmp/claude-0/s3/mo/fut/g/$id.lean $R/.oma/formal-conjectures/OMAStatements/$mod.lean
cd $R/.oma/formal-conjectures && export PATH=$HOME/.elan/bin:$PATH ELAN_NO_OVERRIDE_NOTICE=1 && timeout 900 lake build OMAStatements.$mod 2>&1 | grep -v "declaration uses" | tail -3

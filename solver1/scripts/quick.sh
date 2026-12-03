#!/bin/bash
# quick compile of a proof file inside the FC checkout (after its imports are built once)
. /tmp/claude-0/work/env.sh
cd /tmp/claude-0/work/open-math-agents/.oma/formal-conjectures && lake env lean "/tmp/claude-0/work/open-math-agents/$1" 2>&1 | grep -v 'elan self-update' | head -${2:-60}

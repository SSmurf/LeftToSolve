#!/bin/bash
# lean.sh <file> : compile a scratch file in the check env
export PATH=$HOME/.elan/bin:$PATH
f=$(readlink -f "$1"); cd /home/user/open-math-agents/.oma/formal-conjectures && lake env lean -DmaxErrors=200 "$f" 2>&1 | head -${2:-60}

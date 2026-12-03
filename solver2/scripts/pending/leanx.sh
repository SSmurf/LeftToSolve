#!/bin/bash
# leanx.sh <file> [lines] : compile and report exit status
export PATH=$HOME/.elan/bin:$PATH
f=$(readlink -f "$1"); cd /home/user/open-math-agents/.oma/formal-conjectures
lake env lean -DmaxErrors=200 "$f" > /tmp/claude-0/pend/w/leanx.out 2>&1
echo "EXIT=$?"; head -${2:-40} /tmp/claude-0/pend/w/leanx.out

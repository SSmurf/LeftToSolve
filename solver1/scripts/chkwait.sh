#!/bin/bash
# wait for the first batch to finish, then check the rest
while ! grep -q DONE /tmp/claude-0/work/scratch/chk16.txt; do sleep 20; done
/tmp/claude-0/work/scratch/chkall.sh /tmp/claude-0/work/scratch/rest43.txt /tmp/claude-0/work/scratch/chk43.txt

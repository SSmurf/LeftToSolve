#!/bin/bash
until grep -q DONE /tmp/claude-0/work/scratch/chk43.txt; do sleep 20; done
/tmp/claude-0/work/scratch/chkall.sh /tmp/claude-0/work/scratch/new6.txt /tmp/claude-0/work/scratch/chk6.txt

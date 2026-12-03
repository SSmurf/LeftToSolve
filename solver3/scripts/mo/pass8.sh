#!/bin/bash
cd /tmp/claude-0/s3/mo
python3 rej10.py > rej10.log 2>&1
(cd /home/user/lefttosolve2/open-math-agents && git fetch -q --depth 1 origin main && git ls-tree --name-only FETCH_HEAD statements/ | sed 's#statements/##; s#\.lean$##' ) > main_ids_now.txt
python3 fut8prep.py > fut8/prep.log 2>&1
python3 fut8/scan.py > fut8/scan.log 2>&1
python3 fut8/fetch2.py > fut8/fetch.log 2>&1
echo PASS8 DONE; cat rej10.log fut8/prep.log fut8/scan.log fut8/fetch.log | tail -12

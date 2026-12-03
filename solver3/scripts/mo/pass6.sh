#!/bin/bash
cd /tmp/claude-0/s3/mo
python3 rej8.py > rej8.log 2>&1
(cd /home/user/lefttosolve2/open-math-agents && git fetch -q --depth 1 origin main && git ls-tree --name-only FETCH_HEAD statements/ | sed 's#statements/##; s#\.lean$##' ) > main_ids_now.txt
python3 fut6prep.py > fut6/prep.log 2>&1
python3 fut6/scan.py > fut6/scan.log 2>&1
python3 fut6/fetch2.py > fut6/fetch.log 2>&1
echo PASS6 DONE; cat rej8.log fut6/prep.log fut6/scan.log fut6/fetch.log | tail -12

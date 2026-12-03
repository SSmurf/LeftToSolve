#!/bin/bash
cd /tmp/claude-0/s3/mo
python3 futS/scan.py > futS/scan.log 2>&1
python3 futS/fetch2.py > futS/fetch.log 2>&1
echo PASSS DONE; cat futS/scan.log futS/fetch.log | tail -8

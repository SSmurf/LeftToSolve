#!/usr/bin/env bash
# usage: prs.sh <id>  -> lists PRs upstream mentioning the id in the title
for id in "$@"; do
gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr $id in:title" 2>/dev/null | python3 -I -c '
import json,sys
try: d=json.load(sys.stdin)
except Exception as e: print(sys.argv[1],"ERR"); sys.exit()
print(sys.argv[1], d.get("total_count"), "; ".join("#%s %s [%s%s] %s @%s"%(i["number"],i["title"][:50],i["state"],"/merged" if (i.get("pull_request") or {}).get("merged_at") else "",i["created_at"][5:16],i["user"]["login"]) for i in d.get("items",[])))' "$id"
done

#!/bin/sh
# usage: prcheck.sh <id>  -- lists PRs (any state) whose title mentions the id
curl -sS -m 20 "https://api.github.com/search/issues?q=repo:lefttosolve2/open-math-agents+is:pr+$1+in:title" | python3 -I -c 'import json,sys;d=json.load(sys.stdin);print(sys.argv[1],"PRs:",d.get("total_count"),d.get("message") or "");[print("  ",i["number"],i["state"],i["title"],i["user"]["login"],i["created_at"],"merged" if i.get("pull_request",{}).get("merged_at") else "", "comments",i["comments"]) for i in d.get("items",[])]' "$1"

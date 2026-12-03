import json, subprocess, time, sys, urllib.parse
out = {}
cursor = '2026-11-01T00:00:00Z'
while True:
    got_new = 0; last = cursor
    for page in range(1, 11):
        q = 'repo:lefttosolve2/open-math-agents is:pr is:open created:>=' + cursor
        url = 'https://api.github.com/search/issues?q=' + urllib.parse.quote(q) + '&per_page=100&sort=created&order=asc&page=%d' % page
        for attempt in range(4):
            r = subprocess.run(['curl', '-sS', '-m', '30', url], capture_output=True, text=True)
            try:
                d = json.loads(r.stdout)
            except Exception:
                d = {}
            if 'items' in d: break
            time.sleep(20)
        items = d.get('items', [])
        for i in items:
            if i['number'] not in out:
                got_new += 1
                out[i['number']] = {'n': i['number'], 't': i['title'], 'u': i['user']['login'], 'c': i['created_at'], 'k': i.get('comments', 0)}
            last = max(last, i['created_at'])
        time.sleep(2.2)
        if len(items) < 100: break
    json.dump(list(out.values()), open('/tmp/claude-0/work/open_prs.json', 'w'))
    print(cursor, len(out), flush=True)
    if got_new == 0 or last == cursor: break
    cursor = last
print('DONE', len(out))

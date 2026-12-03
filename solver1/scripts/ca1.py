def rows(R, T):
    # row n as dict over positions -W..W with background tracked
    W = T + 3
    cur = {i: (1 if i == 0 else 0) for i in range(-W - T, W + T + 1)}
    bg = 0
    out = [(dict(cur), bg)]
    for n in range(T):
        nxt = {}
        for i in cur:
            l = cur.get(i - 1, bg); c = cur[i]; r = cur.get(i + 1, bg)
            nxt[i] = (R >> (4 * l + 2 * c + r)) & 1
        bg = (R >> (7 * bg)) & 1
        cur = nxt
        out.append((dict(cur), bg))
    return out
def digits(R, n, rs):
    row = rs[n][0]
    return sum(10 ** k for k in range(2 * n + 1) if row[n - k])
T = 12
r231 = rows(231, T); r229 = rows(229, T)
a = [digits(231, n, r231) for n in range(T + 1)]
b = [digits(229, n, r229) for n in range(T + 1)]
print(a[:8]); print(b[:8])
for n in range(3, T + 1):
    print(n, a[n] == 101 * a[n - 1] - 100 * a[n - 2], 101 * a[n - 1] - 100 * a[n - 2] == b[n])
# gf check: coefficients of mk a * (1-X)(1-100X) = 1+9X+100X^2
for n in range(0, 8):
    c = a[n] - 101 * (a[n - 1] if n >= 1 else 0) + 100 * (a[n - 2] if n >= 2 else 0)
    print(n, c)

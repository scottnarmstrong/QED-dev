"""rowscheck.py : reads the rows back from the Lean files and compares them with d12456.d (all rows, values at d = 0..7) and with the list of the
rows that the solver leaves out (omitted.tsv.gz: mark, key, coefficients). Own decoding, nothing from hostfile.py."""
import re, gzip, collections, hashlib
J = ((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/ideas/check-count/pm/whole/joint/target/'); P = ((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/')
D = collections.defaultdict(dict); O = collections.defaultdict(dict)
for l in open(P + 'target/w/d12456.d'):
    w = list(map(int, l.split())); t = w[17:]; D[w[0] * 0 + w[1]][tuple(w[2:16])] = tuple(sum(c * d ** a for a, b, c in zip(t[::3], t[1::3], t[2::3])) for d in range(8))
for l in gzip.open(P + 'joint478target/omitted.tsv.gz', 'rt'):
    w = l.rstrip('\n').split('\t')
    if w[0] == 'joint': O[int(w[1])][int(w[5]) - int(w[1]) * 2 ** 56] = (int(w[3]), tuple(map(int, w[6:13])))
n = z = 0; bad = collections.Counter()
for h in range(17):
    t = open(J + 'Host%d.lean' % h).read(); s = t.split('targetChunks%d r"' % h, 1)[1].split('"', 1)[0].split(); last = -1; seen = set(); sz = set()
    for w in s:
        x = 0
        for c in reversed(w): x = x * 64 + ord(c) - 48
        while x:
            r = x % 2 ** 256; x //= 2 ** 256; y = r % 2 ** 64; key = y % 2 ** 56; e = tuple(int(c, 16) - 6 for c in reversed('%014x' % key)); mk = r // 2 ** 64 % 256
            c = tuple(r // 2 ** (72 + 24 * k) % 2 ** 24 - 2 ** 23 for k in range(7)); n += 1
            bad['order'] += y <= last; last = y; bad['host'] += y // 2 ** 56 != h; seen.add(e); bad['top'] += r // 2 ** 240 != 0
            bad['value'] += D[h].get(e) != tuple(sum(q * (d - 4) ** k for k, q in enumerate(c)) for d in range(8))
            if mk: z += 1; sz.add(key); bad['mark'] += O[h].get(key) != (mk, c)
    bad['missing'] += len(D[h].keys() - seen); bad['more'] += len(seen - D[h].keys()); bad['omitted'] += len(O[h].keys() ^ sz)
print('rows', n, 'marked', z, 'in the lists', sum(map(len, D.values())), sum(map(len, O.values())), 'differences', dict(bad))

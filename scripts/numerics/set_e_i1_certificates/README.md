# Set (e), integral I₁: the two exact certificates of the old route

Offline checks, **not Lean proofs**. Context: `docs/campaign/SETE-I1-ROUTES.md`, section 2.
Python 3 standard library only; no other files. Run from anywhere:

    PYTHONDONTWRITEBYTECODE=1 python3 cert.py     # about the sum B> + B< + E1' + C6'
    PYTHONDONTWRITEBYTECODE=1 python3 checkA.py   # about the sum A + S1 + S2 + C3 + C4'

Do not use `python3 -I` or `-P`: `checkA.py` imports `cert.py` from its own directory.

| file | content |
| --- | --- |
| `cert.py` | checker of `raw_cert.jsonl`; also defines words, shuffle, regularization, the relations |
| `raw_cert.jsonl` | 549 rows |
| `raw4.jsonl` | input words of B> + B< + E1' + C6': entries `[word, exponents, coefficient]` |
| `checkA.py` | checker of `certA.jsonl` |
| `certA.jsonl` | 99 rows |
| `Awords.json` | input words of A, S1, S2, C3, C4' (the key `C4` is C4') |

**Words.** I(w) is the iterated integral over 0 < y1 < ... < yn < 1; letter 0 is dy/y, letter a = 1, −1,
2, −2 is dlog(1 − η y) with η = 1, −1, i, −i. In the input files the letter `k` is dlog(1 + y²), and the
exponents are those of ζ(2), ζ(3), ζ(5), log 2, (unused), Li4(1/2), Li5(1/2).

**Rows** are `[op, u, v, r, c]`: the relation `op` on u (and v), shuffled with the word r, times c.
`D`: pullback under y = (1−x)/(1+x) minus identity. `S`: pullback under y = x², minus identity.
`P`: signed stuffle minus shuffle of u, v. (`H`, the case u = [1], is accepted but unused.)

**What a success proves.** An exact rational identity: the rows sum to
(input words) + 63/4 ζ(5) − 6 ζ(2)ζ(3), respectively (input words) − 43/4 ζ(5) + 3 ζ(2)ζ(3), after
shuffle regularization (and, for `raw_cert`, taking real parts). It assumes that the relations D, S, P
hold for these integrals (P needs a limit argument when a factor converges only conditionally), and that
the input words are the integrals named: they were produced by a separate word-integration program, not
included here and checked against it only at points.

The data are copied unchanged; in the two scripts only the file paths were changed. The last line of
`cert.py` is a self-test that a planted error in the goal is detected.

## Output

    raw4 terms 750 expanded 554
    goal words by weight Counter({5: 183, 4: 52, 3: 11, 2: 3})
    raw_cert Counter({'S': 220, 'P': 180, 'D': 149}) 549 words 249
    CERT == GOAL: True
    planted goal error detected: True

    goal words 7 rows {'D': 51, 'P': 24, 'S': 24} CERT_A == GOAL_A: True max letters in S rows {0, 1}

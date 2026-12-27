"""The Lean files of the finite step for the counterterms and for the certificates of the pairs.

usage: finstep_certs.py      writes QED_OUT/FinStep:
  CtRow                  the exact reduction of the counterterms, and its comparison with `ctRow`
  PairCert0, ..., 7      the certificates of the 19 pairs agree with the reductions in `Pairs`
  PairCerts              all 19 pairs together

A certificate of a pair is an equation modulo a power e^E of e = d - 4. The coefficients of some
masters have poles which cancel only in the sum, so for the reduction more orders in e of the common
denominator q, and for some pairs of the masters, are needed. They are taken from the solutions
QED_WORK/sol/TAG.sol, which are known modulo e^9.
"""
import math, pickle, re
import paths
from finstep_data import FOLDER, body, from_d, pack, pair, sector, sign, unpack, value
from finstep_exact import outer
from finstep_lean import (END, MODULE, bound, bounds, define, get, label_table, lift, numbers, row_text, start, wrap,
                          write)
from finstep_series import Row, load

LEMMAS = '''\
/-- The sum of two polynomials in `T`. -/
def addZ : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addZ p q

theorem ev_addZ (T : ℝ) : ∀ p q : List ℤ, ev (addZ p q) T = ev p T + ev q T
  | [], q => by simp [addZ, ev_nil]
  | a :: p, [] => by simp [addZ, ev_nil]
  | a :: p, b :: q => by
    rw [addZ, ev_cons, ev_cons, ev_cons, ev_addZ T p q]
    push_cast
    ring

/-- The polynomial `r + (d - 4) p` in `d` and `T`; the outer list belongs to `d`. -/
def stepD (r : List ℤ) : List (List ℤ) → List (List ℤ)
  | [] => [r]
  | q :: p => addZ r (q.map (-4 * ·)) :: stepD q p

theorem ev_map_mul (c : ℤ) (T : ℝ) (p : List ℤ) : ev (p.map (c * ·)) T = c * ev p T := by
  induction p with
  | nil => simp [ev_nil]
  | cons a p ih =>
    rw [List.map_cons, ev_cons, ev_cons, ih]
    push_cast
    ring

theorem pv_stepD (d T : ℝ) : ∀ (p : List (List ℤ)) (r : List ℤ),
    pv (stepD r p) d T = ev r T + (d - 4) * pv p d T
  | [], r => by simp [stepD, pv_cons, pv_nil]
  | q :: p, r => by
    rw [stepD, pv_cons, pv_stepD d T p q, ev_addZ, ev_map_mul, pv_cons]
    push_cast
    ring

/-- A polynomial in `t = d - 4` as a polynomial in `d`. -/
def shiftD : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: p => stepD r (shiftD p)

theorem pv_shiftD (d T : ℝ) : ∀ p : List (List ℤ), pv (shiftD p) d T = pv p (d - 4) T
  | [] => rfl
  | r :: p => by rw [shiftD, pv_stepD, pv_shiftD d T p, pv_cons]

/-- The list of the terms, with the powers of `d` from `i` on. -/
def flatD (i : ℕ) : List (List ℤ) → PolyXY
  | [] => []
  | r :: p => (rowD 0 r).map (fun u => (i, u.2.1, u.2.2)) ++ flatD (i + 1) p

theorem evL_flatD (d T : ℝ) : ∀ (p : List (List ℤ)) (i : ℕ),
    evL (flatD i p) d T = d ^ i * pv p d T
  | [], i => by simp [flatD, pv_nil]
  | r :: p, i => by
    have h : ∀ (r : List ℤ) (j : ℕ), evL ((rowD j r).map fun u => (i, u.2.1, u.2.2)) d T =
        d ^ i * (T ^ j * ev r T) := by
      intro r
      induction r with
      | nil => simp [rowD, ev_nil]
      | cons c r ih =>
        intro j
        rw [rowD, List.map_cons, evL_cons, ih, ev_cons]
        ring
    rw [flatD, evL_append, h, evL_flatD d T p, pv_cons]
    ring

/-- **The check that `r` has the denominator `q` and the coefficients `R`**, as `exactOk`, for
polynomials with many terms. -/
noncomputable def combOk (W : ℕ) (q : List PolyXY) (R : CombL) (r : PRow) : Bool :=
  (R.all (fun u => cols.contains u.1) && same 64 40 q (fc r.con :: monD facsX r.exp)) &&
    (List.range 87).all fun m =>
      same W 40 [coefOf R (cols.getD m 0)] [flatD 0 (shiftD (polyOfNat (r.num.getD m 0)))]

/-- **A combination with a common denominator by the integrals `cols`.** -/
theorem polyComb_val {W : ℕ} {q : List PolyXY} {R : CombL} {r : PRow} (H : combOk W q R r = true)
    (d T : ℝ) : (polyComb 1 q R).val prob d T =
      ∑ m : Fin 87, r.red.val facsX m (d - 4) T * labelVal prob d T (cols.getD m 0) := by
  rw [combOk] at H
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_range] at H
  obtain ⟨⟨h1, h2⟩, h3⟩ := H
  have h5 : ∀ t ∈ polyComb 1 q R, t.2 ∈ cols := fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact h1 u hu
  rw [Comb.val_eq_coef cols_nodup d T h5, sum_getD _ cols length_cols]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h6 := prod_same (h3 m m.2) d T
  have h7 := prod_same h2 d T
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h6 h7
  rw [prod_monD, show evL (fc (r.con : ℤ)) d T = (r.con : ℝ) by simp [fc]] at h7
  rw [coef_polyComb, h6, h7, evL_flatD, pow_zero, one_mul, pv_shiftD, RedRow.val, num_getD,
    one_mul]
  rfl

theorem ctRed_val (d T : ℝ) :
    ctRed.val prob d T = (polyComb 1 (fc 64 :: qTot) rTot).val prob d T := by
  have h : evL (fc 64) d T = 64 := by simp [fc]
  simp only [ctRed, polyComb, Comb.val, List.map_map, Function.comp_def, CtRed.facR,
    List.map_cons, List.prod_cons, h, one_mul]

'''

FILES = ['A0 A1 B0 B1', 'C0', 'C1', 'D0 D1', 'D2', 'G0 H0 H1 I0 J0 J1', 'B2', 'G2 I1 J2']
SHORT = ['C0', 'C1']                         # here the certificate itself is sufficient


def counterterms(d, row, poles):
    """CtRow.lean; the reduction `ctRow` is given"""
    q = re.findall(r'f\w(?: \d+)?', body('CtRed/Total.lean', 'qTot'))
    n = q.count
    exp = [n('fd 4'), n('ft 0'), 0, 0, n('ft 4')] + [0] * 12 + [n('fd 3'), n('fd 5'), n('f3 8'), n('f3 10'), n('fm')]
    assert sum(exp) == len(q)
    at, num = {x: i for i, x in enumerate(d['label'].values())}, {}
    for x, p in re.findall(r'\((\d+), (p\w+)\)', body('CtRed/Total.lean', 'rTot')):
        o = {}
        for a, b, c in from_d(value('CtRed/Total.lean', p)):
            l = o.setdefault(b, [])
            l += [0] * (a + 1 - len(l))
            l[a] += c
        num[at[int(x)]] = outer(o, 0)
    exact = Row(64, exp, num)
    W, D, J, K, E = bounds([((1, [], [[1]]), exact), ((1, [], [[-1]]), row)], 1, poles)
    t = start([MODULE + '.ExactBase', MODULE + '.Vertex'], 'The counterterms by the independent integrals', '''\
Generated file. `ctExact` contains the exact coefficients of the fourteen products of the
counterterms in `t = d - 4`, over the factors `facsX`. The reduction `ctRow` agrees with it up to the order `1`:
`ctHolds`.''', '''
open QED.DimReg.GaussCert
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.FourLoop.QuenchedLoop.Num.Red (pv pv_nil pv_cons)
''')
    t += 'open CtRed (fc same qTot rTot ctRed)\n\n/-- The exact coefficients of the counterterms. -/\n' + define('ctExact', 'PRow', row_text(exact))
    t += '\n' + LEMMAS + 'theorem ctExact_ok : combOk 128 (fc 64 :: qTot) rTot ctExact = true := by decide +kernel\n\n'
    t += wrap(f'theorem ctCut : cutOk {W} {D} {J} {K} {numbers(E)} 1 ctExact ctRow = true := by', '    ')
    t += '\n  decide +kernel\n\n/-- **The reduction of the counterterms.** -/\ntheorem ctHolds : CtHolds :=\n  '
    t += wrap('order_of_exact (r := ctExact) (Near.of_forall fun d _ T _ => (ctRed_val d T).trans (polyComb_val ctExact_ok d T)) ctCut', '    ')
    write('CtRow', t + '\n\n' + END)


class Certificate:
    """the data of the certificate of a pair, read from its Lean files"""

    def __init__(s, x):
        s.x, s.k = x, sector(x.lower())
        t = '\n'.join(f.read_text() for f in sorted((paths.SRC / f'Cut{x}').glob('*.lean')))
        ints = lambda u: tuple(map(int, re.findall(r'-?\d+', u)))
        s.box = ints(re.search(r'def box : Box := ⟨([^⟩]*)⟩', t)[1])
        s.q = [tuple(int(y, 0) for y in z.split(',')) for p in re.findall(r'def q\d* : Poly3 :=\s*(\[.*?\])\n\n?', t, re.S)
               for z in re.findall(r'\(([^)]*)\)', p)]
        s.v = int(re.search(r'theorem q_low : q\.low (\d+)', t)[1])
        s.masters = [ints(z) for z in re.findall(r'\(\[([-\d,\s]+)\], ', t.split('def masters', 1)[1].split('\n\n')[0])]


def higher(c, row, lev, classes, poles):
    """the further terms of q, and of the masters {label: [(power of T, coefficient of e^E)]}"""
    q, Y = pair(c.x.lower())
    E = c.box[3]
    assert sorted((a, b, z) for a, b, _, z in c.q) == sorted(u for u in q if u[1] <= max(u[1] for u in c.q) and u[2])

    def need(r):                             # the order in e to which a factor of the reduction r is needed
        first = lambda p: next(i for i, l in enumerate(p) if any(l))
        return max([0] + [c.v + 1 + poles[m] + get(r.exp, 0) - first(p) for m, p in r.num.items() if any(map(any, p))])
    more = {}
    for n, y in Y.items():
        k = need(classes[lev[pack(c.k, n)][1]])
        assert k <= E + 1
        l = [(a, E, 0, sign(n) * z) for a, b, z in y if E <= b < k and z]
        if l:
            more[pack(c.k, n)] = l
    return sorted((a, b, 0, z) for a, b, z in q if E <= b < need(row) and z), dict(sorted(more.items(), key=lambda u: unpack(u[0])[1]))


def certificate_bounds(c, qx, more, row, lev, classes, poles):
    """W, D, J, K, E for `certOk`"""
    _, H, D, e, _ = c.box
    use = [classes[lev[pack(c.k, n)][1]] for n in c.masters]
    K = math.lcm(*(r.con for r in use + [row]))
    E = [max(get(r.exp, i) for r in use + [row]) for i in range(max(len(r.exp) for r in use + [row]))]
    first = e * (1 << (H - 1 + D)) + (1 << 31)
    norm = lambda p: (sum(abs(x) << i for i, x in p), max(i for i, _ in p) + 1)
    terms = [((first, D + 1), r) for r in use] + [(norm([(a, z) for a, _, _, z in c.q + qx]), row)]
    terms += [(norm([(a, z) for a, _, _, z in l]), classes[lev[x][1]]) for x, l in more.items()]
    size, top = [0] * len(poles), D + 1
    for (u, n), r in terms:
        u, n = lift(u, n, K, E, r.con, r.exp)
        top = max(top, n)
        for m, p in r.num.items():
            v, l = bound(p)
            size[m] += u * v
            top = max(top, n + l)
    J = max([max(poles) + 1 + c.v + get(E, 0)] + [1 + c.v - lev[pack(c.k, n)][0] for n in c.masters])
    return max(2 * max(size), 2 * first).bit_length(), top + 1, J, K, E


def not_zero(c):
    """the proof that q has no zero at a value of T which is not excluded, from the file of the pole"""
    x, s = c.x, (paths.SRC / f'Cut{c.x}/Pole.lean').read_text()
    s = s[s.index('theorem tendsto_bare_of_ne'):]
    excluded = re.findall(r'\(h(\d)\s*:\s*T₀\s*≠\s*([^)]*)\)', s.split('Tendsto', 1)[0])
    o = f'theorem ne_pair{x} {{T₀ : ℝ}} (ht₀ : 0 < T₀) (hT : T₀ ∉ badSet) :\n    (Cut{x}.q.high {c.v}).eval T₀ 0 1 ≠ 0 := by\n'
    for i, v in excluded:
        o += f'  have h{i} := ne_bad hT (c := {v}) (by simp [badSet])\n'
    if x in ('B0', 'G2'):                    # a quadratic factor without real zeros
        o += f'  have h{len(excluded)} := quad_{x.lower()} ht₀ hT\n'
    return o + s[s.index('  have h : '):s.index('  rw [q_lead]')].rstrip() + f'''
  refine eval_ne_of_complex ?_
  rw [Cut{x}.q_lead]
  exact_mod_cast h

'''


def pair_file(c, row, lev, classes, poles):
    x, l = c.x, c.x.lower()
    check = lambda ex, q, b: wrap(f'theorem certPair{x} : certOk{"X" if ex else ""} lev {b[0]} {b[1]} {b[2]} {b[3]} {numbers(b[4])} Cut{x}.box '
                                  f'{q} {c.v} 1 {c.k} Cut{x}.masters {ex}1 pair{x} = true := by', '    ') + '\n  decide +kernel\n\n'
    if x in SHORT:
        t = check('', f'Cut{x}.q', certificate_bounds(c, [], {}, row, lev, classes, poles))
        return t + not_zero(c) + f'''/-- The reduction of the bare density `{l}`. -/
theorem pairHolds{x} (hL : LevHolds) : BigO badSet 1 fun d T =>
    bare{x}.val prob d T - colSum pair{x} d T :=
  bigO_cert (w := 1) (w₀ := 1) certPair{x}
    (BigO.zero.congr (Near.of_forall fun _ _ _ _ => (sub_self _).symm)) le_rfl hL Cut{x}.q_low
    fun _ h0 hT => ne_pair{x} h0 hT

'''
    qx, more = higher(c, row, lev, classes, poles)
    t, cells = '', lambda p: '[' + ', '.join(map(str, p)) + ']'
    if more:
        t += f'/-- Terms of higher order in `d - 4` of the coefficients of some masters for the pair `{l}`. -/\n'
        t += define(f'ex{x}', 'List (ℕ × Poly3)', numbers(f'({k}, {cells(p)})' for k, p in more.items()), '    ') + '\n'
    t += f'/-- Terms of higher order in `d - 4` of the denominator for the pair `{l}`. -/\n' + define(f'qx{x}', 'Poly3', cells(qx), '    ') + '\n'
    t += check(f'ex{x} ' if more else '', f'(Cut{x}.q ++ qx{x})', certificate_bounds(c, qx, more, row, lev, classes, poles)) + not_zero(c)
    f, p, target, top, i = re.search(r'show bareVal d T (\d+) (\d+) = \(\((\w+ \d+)\)\.map.*?\(top(\w) (\d+)\)',
                                     (paths.SRC / f'Cut{x}/Pole.lean').read_text(), re.S).groups()
    t += f'''theorem pole_bare{x} : BigO badSet (-((3 : ℕ) : ℤ)) fun d T => (bareVal d T {f} {p}).re := by
  refine bigO_bare (k := {c.k}) (by decide +kernel)
    (fun T₀ h => Cut{x}.pole_sound toFour_nhds toFour_irr_real h) Cut{x}.target_pole
    fun d T hd hd' hT => ?_
  have h := checkT_sound (good hd hd' hT) Cut{x}.density_ok
  rw [evL_cons, evL_nil, tgLabels_cut (by decide +kernel) Cut{x}.target_ok 1] at h
  rw [← h, show bareVal d T {f} {p} = (({target}).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (top{top} {i})).sum from rfl]
  simp

/-- The reduction of the bare density `{l}`. -/
theorem pairHolds{x} (hL : LevHolds) : BigO badSet 1 fun d T =>
    bare{x}.val prob d T - colSum pair{x} d T :=
  {'pair_extra' if more else 'pair_den'} certPair{x} hL small_{x} pole_bare{x} Cut{x}.q_low (fun _ h0 hT => ne_pair{x} h0 hT)
    (by decide +kernel)'''
    if more:
        t += '\n    (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel))'
    return t + '\n\n'


def main():
    d = load()
    _, _, orders, classes, pairs = pickle.loads((FOLDER / 'rows.pkl').read_bytes())
    poles, lev = [d['pole'][m] for m in d['columns']], label_table(d, orders)
    counterterms(d, pairs['ct'], poles)
    for i, names in enumerate(FILES):
        t = start([MODULE + '.PairBase'], 'Reductions of the bare densities from their certificates: ' + ', '.join(f'`{x}`' for x in names.split()), '''\
Generated file. For each of these pairs of a family and a massive photon the kernel checks that the
certificate and the reductions `lev` of its masters give the combination of the integrals `cols` in
`Pairs`.''', '''
open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
''')
        write(f'PairCert{i}', t + ''.join(pair_file(Certificate(x), pairs[x.lower()], lev, classes, poles) for x in names.split()) + END)
    t = start([f'{MODULE}.PairCert{i}' for i in range(len(FILES))], 'The reductions of all bare densities', '''\
`pairsHold_of`: the reductions `pairRed` of the bare densities of the 19 pairs hold, if the
reductions in `lev` hold.''')
    names = ', '.join(f'pairHolds{x} hL' for x in sorted(x.upper() for x in d['pairs']))
    write('PairCerts', t + '''/-- **The reductions of the 19 pairs hold.** -/
theorem pairsHold_of (hL : LevHolds) : PairsHold := by
  simp only [PairsHold, pairs, List.forall_mem_cons]
  ''' + wrap(f'exact ⟨{names}, List.forall_mem_nil _⟩', '    ') + '\n\n' + END)


if __name__ == '__main__':
    main()

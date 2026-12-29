"""wrong.py FOLDER PREFIX NAMESPACE IMPORT OUT : right and wrong inputs for a host with products, for the smallest group with a small factor and at
least two lines with divided registers: another small factor, another line of the group, another divisor, notes exchanged in the sum"""
import sys, re
D, P, ns, imp, out = sys.argv[1:]; rd = lambda n: re.sub(r'\s+', ' ', open(D + P + n + '.lean').read())
N, L, S, B, F = map(rd, ('Notes', 'Long', 'Small', 'Blocks', 'Sum'))
src = re.findall(r'theorem source(\d+)_(\d+) .*?line_source_list \(table\d+_value d\) \((\S+?) d\) \(M := (\[[^\]]*\])\).*?\(o := ([^)]*)\) \(a := ([^)]*)\)', N); by = {}
for y, i, v, M, o, a in src: by.setdefault(int(y), []).append((int(i), v, M, o, a))
size = {int(y): len(t.split()) for y, t in re.findall(r'label_list table(\d+) "([^"]*)"', N)}
js = {int(y): [[int(j) for j in x.split(',') if j.strip()] for x in re.findall(r'\]\), [^,]*, \[([\d, ]*)\]⟩', g)] for y, g in re.findall(r'def group(\d+) : Group := ⟨(.*?\]⟩)', B)}
gs = {int(y): g for y, g in re.findall(r'def group(\d+) : Group := ⟨(.*?)⟩\]⟩', B)}
use = {y: sorted({j for x in re.findall(r', \[([\d, ]*)\]$|, \[([\d, ]*)\]⟩', g) for z in x if z for j in map(int, z.split(','))}) for y, g in gs.items()}
small = re.findall(r'(small\d+)⟩', S[S.index('def small :'):])
y = min((y for y in by if len(by[y]) > 1 and use.get(y) and len({l[2] for l in by[y]}) > 1 and all(l[1].startswith('long') for l in by[y])), key=lambda y: size[y])
j = use[y][0]; other = next(x for x in small if x != small[j]); l0, l1 = by[y][:2] if by[y][0][2] != by[y][1][2] else (by[y][0], next(l for l in by[y] if l[2] != by[y][0][2]))
reg = 'long%d_%d' % (y, l0[0]); c = int(re.search(r'theorem %s\.value .*?\(c := (\d+)\)' % reg, L)[1]); order = re.findall(r'\((\d+), (note\w+)\)', F)
names = [n for _, n in order]; p0, p1 = (names.index('note%d_%d' % (y, l[0])) for l in (l0, l1)); ok = re.search(r'theorem sum_ok : (okHost \(.*?sum\.parts \d+) \(sources \+\+ (\[.*?\])\) = true', F)
T = lambda n, l, a, M=None, o=None: f'okList (fun i => ({M or l[2]} : List ℕ).getD i 0) ({o or l[3]}) table{y} (({n}).map fun e => (e.1, scaleL ({a}) e.2))'
ex = lambda t, v: f'example : {t} = {v} := by decide +kernel\n'
n0, n1 = 'note%d_%d' % (y, l0[0]), 'note%d_%d' % (y, l1[0]); a = l0[4]; sw = f'(sources.set {p0} ({order[p0][0]}, {n1})).set {p1} ({order[p1][0]}, {n0})'
t = f'''import {imp}
/-! Right and wrong inputs for the tests of a host with products, for the group {y}. -/
set_option Elab.async false
set_option linter.style.longLine false
open QED.DimReg QED.DimReg.GaussCert
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.LineTrace (scaleL)
open {ns}
#print axioms sum_termLabels
#check @sum_termLabels
/-- The small factors, but the factor {j} with the list of another one. -/
noncomputable def exchanged : List SmallFactor := small.modify {j} fun s => {{ s with A := {other} }}
-- the list of the group: right, then with another small factor, a term left out, shortened, doubled, one label changed
''' + ex(f'sameT (group{y}.merged small) table{y}', 'true') + ex(f'sameT (group{y}.merged exchanged) table{y}', 'false') + ex(f'sameT (({{ group{y} with ts := group{y}.ts.tail }} : QED.FourLoop.LineTrace.PackedSound.Groups.Group).merged small) table{y}', 'false') + ex(f'sameT (group{y}.merged small) table{y}.tail', 'false') + ex(f'sameT (group{y}.merged small) (table{y}.map fun e => (e.1, scaleL 2 e.2))', 'false') + ex(f'sameT (group{y}.merged small) (table{y}.map fun e => (e.1 + 1, e.2))', 'false') + '-- the factors of the terms: the small ones in another order\n' + ex(f'group{y}.ok small', 'true') + ex(f'group{y}.ok small.reverse', 'false') + f'''-- the note of the line {l0[0]}: right, then the note of the line {l1[0]}, the exponents of the line {l1[0]}, another divisor, another sign, an entry left out
''' + ex(T(n0, l0, a), 'true') + ex(T(n1, l0, a), 'false') + ex(T(n0, l0, a, M=l1[2]), 'false') + ex(T(n0, l0, 2 * int(a)), 'false') + ex(T(n0, l0, a, o='-(%s)' % l0[3]), 'false') + ex(T(n0 + '.tail', l0, a), 'false') + f'''/-- The step that divides the register of the line {l0[0]} by {c}. -/
noncomputable def step : Part := {reg}.parts.headD ⟨0, .nil, [], (0, 0), []⟩
-- the division: right, then with another divisor, another sign, the registers exchanged, the register itself
''' + ex(f'okScale 1 0 {c} step', 'true') + ex(f'okScale 1 0 {2 * c} step', 'false') + ex(f'okScale 1 0 {c // 2} step', 'false') + ex(f'okScale 1 0 (-{c}) step', 'false') + ex(f'okScale 0 1 {c} step', 'false') + ex(f'okScale 0 0 {c} step', 'false') + '''-- the sum: right, then the notes of two lines exchanged, the first source left out
''' + ex(f'{ok[1]} (sources ++ {ok[2]})', 'true') + ex(f'{ok[1]} ({sw} ++ {ok[2]})', 'false') + ex(f'{ok[1]} (sources.tail ++ {ok[2]})', 'false')
open(out, 'w').write(t); print('group', y, 'small factor', j, small[j], '->', other, 'lines', l0[0], l1[0], 'divisor', c, 'examples', t.count('example :'))

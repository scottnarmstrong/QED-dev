"""tree.py [-w] HOST.. : the files of the hosts of the joint sum with their final names, in joint/src/QED/FourLoop/GroupV/OtherFive/Host<k>/. All runs of the host must
exist (else it says which are missing); the rows are those of target/Host<k>.lean and must be the sum of the registers. -w: only the words whose
runs exist, with an own list of terms and own rows, for a test of the form (OtherFive/Part<k>/)."""
import sys, json, os
sys.dont_write_bytecode = True; J = ((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/ideas/check-count/pm/whole/joint/'); sys.path[:0] = [J]
import blocks, hostfile, runs, terms, rows
part = '-w' in sys.argv; NS = 'QED.FourLoop.GroupV.OtherFive'; X, N, unknown = blocks.hosts()
for k in map(int, [a for a in sys.argv[1:] if a[0] != '-']):
    R = runs.Runs(0); H = X[k]; D = lambda w: R.D[k, w[0], '.%s [%s]%s' % w[1]]; have = lambda y: os.path.exists(runs.W + 'FactorRuns/Lines%s.lean' % R.part[y])
    miss = [D(w) for w in H['words'] if D(w)[1:] not in R.terms] + ['F%d' % y for y in sorted({g['row'] for g in H['groups']} | {y for y, _ in H['sm']}) if not have(y)]
    if miss and not part: print('host', k, 'missing runs', *miss); continue
    base, ns, C, B, what = ('OtherFive/Host%d/' % k, NS + '.Host%d' % k, 'otherFiveTerms', 'otherFiveTarget', 'the sets 1, 2, 4, 5 and 6')
    tm, imp = NS + '.Target', ['QED.FourLoop.GroupV.OtherFiveSetsValue']; tk = NS + '.Target.Host%d' % k; tns = NS; seq = None
    if part:
        H = dict(words=[w for w in H['words'] if D(w)[1:] in R.terms], groups=[], sm=[]); base = 'OtherFive/Part%d/' % k; PP = NS + '.Part%d.' % k; ns = NS + '.Part%d.Host%d' % (k, k); C = 'partTerms'; B = 'partTarget'; what = 'a test'; tm = PP + 'PartData%d' % k; imp = [PP + 'PartTerms%d' % k]; tk = PP + 'PartTarget%d' % k; tns = NS + '.Part%d' % k
        os.makedirs(J + 'src/QED/FourLoop/GroupV/' + base, exist_ok=True); tx = ',\n  '.join('(%d, (%s : ℚ), [%s])' % (k, c, blocks.ftext(x)) for c, x, _ in H['words'])
        open(J + 'src/QED/FourLoop/GroupV/' + base + 'PartTerms%d.lean' % k, 'w').write(hostfile.HEAD + 'public import QED.FourLoop.GroupV.ReadingTerms\n@[expose] public section\nopen QED.FourLoop.GroupV\nnamespace %s\ndef partTerms : List (Fin 17 × Word.ReadingTerm) := [\n  %s]\nend %s\n' % (tns, tx, tns))
        open(J + 'src/QED/FourLoop/GroupV/' + base + 'PartData%d.lean' % k, 'w').write(hostfile.HEAD + 'public import QED.FourLoop.GroupV.OtherFive.Part%d.PartTarget%d\npublic import QED.FourLoop.GroupV.TargetCoefficients\n@[expose] public section\nnamespace %s\ntheorem nil (k : Fin 17) : TargetRows.Block k [] := ⟨rfl, rfl⟩\nnoncomputable def partTarget : TargetRows.Data where\n  B := ![%s]\n  ok k := by\n    fin_cases k\n    exacts [%s]\nend %s\n' % (k, k, tns, ', '.join('targetChunks%d' % k if i == k else '[]' for i in range(17)), ', '.join('targetBlock%d' % k if i == k else 'nil _' for i in range(17)), tns))
    else: seq = rows.rows_of(k); assert not {g['row'] for g in H['groups']} & unknown, 'records unknown'
    os.makedirs(J + 'src/QED/FourLoop/GroupV/' + base, exist_ok=True); im = ''.join('public import %s\n' % x for x in imp + ['QED.FourLoop.GroupV.TraceLabels.HostGroups', 'QED.FourLoop.GroupV.TraceLabels.Places'])
    bl = blocks.lean(k, H, im, ns=ns[:ns.rindex('.')], C=C, what=what); body = bl.split('noncomputable section\n', 1)[1].rsplit('\nend\nend ', 1)[0] + '\n'
    if H['groups']: open(J + 'src/QED/FourLoop/GroupV/' + base + 'Blocks.lean', 'w').write(hostfile.narrow(bl))
    mod = lambda s: tk if s == 'Target' else (NS + '.Host%d.%s' % (k, s) if not part else PP + 'P%d%s' % (k, s))
    cfg = dict(out=J + 'src/QED/FourLoop/GroupV/' + base, file=lambda s: ('PartTarget%d.lean' % k if s == 'Target' else 'P%d%s.lean' % (k, s)) if part else s + '.lean', ns=ns, C=C, B=B, mod=mod, m=4, lim=300000, theory='QED.FourLoop.GroupV.TraceLabels.HostSources', text='QED.FourLoop.GroupV.ListText', reader='QED.FourLoop.GroupV.TraceLabels.HostReader', what=what, tns=tns, rows=seq, target=part, compact=True, blocks=body, blockimports=imp + ['QED.FourLoop.GroupV.TraceLabels.Places'], targetmod=tm)
    print('host', k, json.dumps(hostfile.write(k, H, R, cfg)), flush=True)

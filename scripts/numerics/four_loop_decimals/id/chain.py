"""The chain of generators under chain/: each stage is a list of commands (directory under chain/,
script, arguments) and the patterns of the Lean files of QED/FourLoop/SetOneD/ which it writes."""
import json

TWO = '001122 001212 001221 010122 010212 011022 012012 012021'.split()
ONE = '00113 00131 00311 01013 01031 01103 01130 01301 01310 03011 03101 03110'.split()
SIX = [w for w in TWO if w not in ('010212', '012012')]
EXIST = {'A': '0 1 3 4 5 10 14 23', 'B': '2 6 7 8 9 11 12 13 15 16 17 18 19', 'C': '20 21 22 24 25 26 27',
         'D': '28 29 30 31 32 33', 'E': '34 35', 'F': '36 37', 'G': '38 39 40', 'H': '41', 'I': '42', 'J': '43'}

# lines of ElectronTable.lean which were edited by hand after generation: (generated, in the repository)
HAND_EDITS = {'ElectronTable.lean': [
    ('`QED.FourLoop.SetOneD.ElectronForm`.', '`QED.FourLoop.SetOneD.ElectronForm`, proved as `Trace.traceStatement` in TraceProof.lean.'),
    ('A word is given\n', 'A word is\ngiven\n'),
]}
HAND_EDITS.update({f'Num/RedSlope{x}.lean': [(
    'masters: rational functions of `t = d - 4` and `s`.\nThe definitions with two numbers `i_a` are the',
    'masters, as rational functions of `t = d - 4` and\n`s`. The definitions with two numbers `i_a` are the')] for x in 'ABCD'})
HAND_EDITS['Num/RedSystem.lean'] = [(
    'The definitions with two\nnumbers `i_a` are the numerators for the row `i` and the master `a`. The lists are written by a\nscript.',
    'The definitions\nwith two numbers `i_a` are the numerators for the row `i` and the master `a`. The lists are\nwritten by a script.')]

# StartVacuum.lean and StartLimit.lean: line breaks changed and "try ring" replaced by "ring" after generation
HAND_EDITS['Num/StartVacuum.lean'] = [
    ('/-- The second Symanzik polynomial of the vacuum integral with two massless and two massive lines. -/\n',
     '/-- The second Symanzik polynomial of the vacuum integral with two massless and two massive\nlines. -/\n'),
    ('    (hU : ∀ x : Fin N → ℝ, ((Label.form l.sector fun k => if h : k < N then x ⟨k, h⟩ else 0).submatrix\n      Fin.castSucc Fin.castSucc).det = S.U.eval x)\n',
     '    (hU : ∀ x : Fin N → ℝ,\n      ((Label.form l.sector fun k => if h : k < N then x ⟨k, h⟩ else 0).submatrix\n        Fin.castSucc Fin.castSucc).det = S.U.eval x)\n'),
    ('  refine val_rest (l := cube) (N := 3) rfl ctTTTSplit hd (by linarith) (slack _ rfl (by decide) h3)\n    (by decide) (by decide) (fun x => ?_) fun x => ?_\n',
     '  refine val_rest (l := cube) (N := 3) rfl ctTTTSplit hd (by linarith)\n    (slack _ rfl (by decide) h3) (by decide) (by decide) (fun x => ?_) fun x => ?_\n'),
    ('      FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.prod_univ_succ, ctTTTU]\n    try ring\n  · simp [cube, ctTTTSplit, FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.sum_univ_succ,\n',
     '      FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.prod_univ_succ, ctTTTU]\n    ring\n  · simp [cube, ctTTTSplit, FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.sum_univ_succ,\n'),
    ('      Fin.prod_univ_succ, ctTTTU, ctTTTΦ]\n    try ring\n\n',
     '      Fin.prod_univ_succ, ctTTTU, ctTTTΦ]\n    ring\n\n'),
    ('  refine val_rest (l := vacTwo) (N := 4) rfl vacTwoSplit hd (by linarith) (slack _ rfl (by decide) h3)\n    (by decide) (by decide) (fun x => ?_) fun x => ?_\n',
     '  refine val_rest (l := vacTwo) (N := 4) rfl vacTwoSplit hd (by linarith)\n    (slack _ rfl (by decide) h3) (by decide) (by decide) (fun x => ?_) fun x => ?_\n'),
    ('      FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.prod_univ_succ, vacU]\n    try ring\n  · simp [vacTwo, vacTwoSplit, FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.sum_univ_succ,\n',
     '      FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.prod_univ_succ, vacU]\n    ring\n  · simp [vacTwo, vacTwoSplit, FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.sum_univ_succ,\n'),
    ('      Fin.prod_univ_succ, vacU, vacTwoΦ]\n    try ring\n\n',
     '      Fin.prod_univ_succ, vacU, vacTwoΦ]\n    ring\n\n'),
    ('  refine val_rest (l := vacFour) (N := 4) rfl vacFourSplit hd (by linarith) (slack _ rfl (by decide) h3)\n    (by decide) (by decide) (fun x => ?_) fun x => ?_\n',
     '  refine val_rest (l := vacFour) (N := 4) rfl vacFourSplit hd (by linarith)\n    (slack _ rfl (by decide) h3) (by decide) (by decide) (fun x => ?_) fun x => ?_\n'),
    ('      FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.prod_univ_succ, vacU]\n    try ring\n  · simp [vacFour, vacFourSplit, FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.sum_univ_succ,\n',
     '      FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.prod_univ_succ, vacU]\n    ring\n  · simp [vacFour, vacFourSplit, FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.sum_univ_succ,\n'),
    ('      Fin.prod_univ_succ, vacU, vacFourΦ]\n    try ring\n\n',
     '      Fin.prod_univ_succ, vacU, vacFourΦ]\n    ring\n\n'),
]
HAND_EDITS['Num/StartLimit.lean'] = [
    ('`restRow k d` are the coefficients of `s ^ k` of the four sums according to the tables, in terms of\nthe three vacuum integrals. `restRow_limit`: with the factors of the renormalized function the poles\nat `d = 4` cancel, and the limit is the value of `startTable`.\n',
     '`restRow k d` are the coefficients of `s ^ k` of the four sums according to the tables, in terms\nof the three vacuum integrals. `restRow_limit`: with the factors of the renormalized function the\npoles at `d = 4` cancel, and the limit is the value of `startTable`.\n'),
    ("theorem near4_pole {q : List ℤ × List ℤ} (h : quotOk (cutPole q) = true) (h' : q.2.head? = some 0) :\n",
     "theorem near4_pole {q : List ℤ × List ℤ} (h : quotOk (cutPole q) = true)\n    (h' : q.2.head? = some 0) :\n"),
]


def indices(work, name):
    with open(work / f'id/dec/pilot/{name}.json') as f:
        return ','.join(str(i) for i in range(len(json.load(f)['certs'])))


def stages(work):
    """name: (needed stages, commands, patterns of the files written)"""
    dec = 'id/dec/'
    out = lambda p: str(work / p)
    num = str(work / 'repo/QED/FourLoop/SetOneD/Num')
    return {
        'matchings': ([], [('id/link', ['gen.py'])], []),
        'electron_table': (['matchings'], [('tab/ef', ['gen.py'])], ['ElectronTable.lean']),
        'sector_data': (['electron_table'],
                        [c for w in TWO for c in [('id/link', ['g1all.py', w, f'y_{w}.json']),
                                                  ('id/link', ['kernel/gen.py', w, 'crit'], f'kernel/crit_{w}.lean')]],
                        []),
        'electron_tables': (['sector_data'], [('tab/pc', ['gent.py', *TWO])],
                            [f'ElectronTable{w}.lean' for w in TWO] + [f'ElectronLink{w}.lean' for w in TWO]),
        'mass_tables': (['electron_table'], [('id/link', ['qdata.py']), ('tab/mass', ['gen.py'])],
                        [f'ElectronMass{k}{w}.lean' for k in ('Table', 'Link') for w in ONE]),
        'd_tables': (['mass_tables'], [('id/dec/gate', ['md/qdatad.py']), ('tab/d', ['gen.py', *ONE])],
                     [f'Num/Table{w}.lean' for w in ONE]),
        'reduction': ([], [('id/ibp3', ['reduce.py', '1']), ('id/ibp3', ['reduce.py', '2']), ('id/ibp3', ['build.py']),
                           ('id/ibp3', ['boundary.py']), ('id/ibp3', ['export.py']),
                           ('id/ibp3', ['certificate.py', 'write'])], []),
        'relations': (['reduction'], [(dec + 'pilot', ['gen.py', 'ALL', out(dec + 'pilot/all.json')]),
                                      (dec + 'pilot', ['zerow.py']),
                                      (dec + 'pilot', ['gennew.py', out(dec + 'pilot/new.json')])], []),
        'sectors': (['relations'], [(dec + 'relations', ['emit.py', 'sectors'])], ['Num/Rel/Sectors.lean']),
        'exist': (['relations'], [(dec + 'relations', ['emit.py', 'exist', 'Exist' + n, *k.split()])
                                  for n, k in EXIST.items()], ['Num/Rel/Exist?.lean']),
        'certificates': (['relations'],
                         [(dec + 'red', lambda: ['rels.py', 'one', 'all', indices(work, 'all')]),
                          (dec + 'red', lambda: ['rels.py', 'one', 'new', indices(work, 'new')]),
                          (dec + 'red', ['rels.py', 'moves'])],
                         ['Num/Rel/CD*.lean', 'Num/Rel/CL*.lean', 'Num/Rel/CertMoves*.lean', 'Num/Rel/CertAll.lean']),
        'words': (['relations', 'electron_tables'],
                  [(dec + 'word', ['emitE.py'], None, {'QEDWORD': w}) for w in TWO if w != '011022']
                  + [(dec + 'word', ['emitLean.py'], None, {'QEDWORD': w})
                     for w in ['010122', '011022'] + [w for w in TWO if w not in ('010122', '011022')]],
                  [f'Num/WordData{w}.lean' for w in TWO] + ['Num/WordRows0*.lean']
                  + [f'Num/{k}{w}.lean' for k in ('Word', 'WordCheck')
                     for w in TWO if w not in ('010122', '011022', '001212')]),
        'word_reductions': (['relations', 'words'],
                            [(dec + 'relations/words', ['genw.py', w, out(dec + f'relations/words/{w}.json')])
                             for w in TWO]
                            + [(dec + 'relations', ['wrel.py', 'one', w]) for w in SIX]
                            + [(dec + 'relations', ['wrel.py', 'moves']),
                               (dec + 'relations', ['words12/gen.py', '010212']),
                               (dec + 'relations', ['words12/gen.py', '012012']),
                               (dec + 'relations', ['words12/writeF.py', '012012', '24'])],
                            ['Num/Red/*.lean']),
        'start_masters': (['relations', 'sector_data'],
                          [(dec + 'word1', ['emitE1.py']), (dec + 'word1', ['none.py']),
                           (dec + 'two', ['gen2.py', '5', '5']), (dec + 'rest', ['taylor.py']),
                           (dec + 'startval', ['emit_masters.py']), (dec + 'startval', ['emit_word.py']),
                           (dec + 'startval', ['emit_one.py'])],
                          [f'Num/StartMasters{n}.lean' for n in ('Rows', 'One', 'Word', 'WordA')] + ['Num/StartMastersData?.lean']),
        'basis': (['reduction'],
                  [('id/dec', ['export.py']), ('id/dec', ['poles/dump.py']),
                   ('id/dec/poles', ['pol.py', '0', '2']), ('id/dec/poles', ['pol.py', '1', '2'])]
                  + [('id/dec', [f'{n}.py']) for n in ('redlab', 'exact', 'cand', 'cand2', 'red_all', 'lat2', 'exactF')], []),
        'closed_system': (['basis', 'relations'],
                          [(dec + 'pilot', ['gen.py', '011022', out(dec + 'pilot/pilot.json')]),
                           (dec, ['closed.py']), (dec, ['emit.py']),
                           (dec + 'rest', ['genrest.py', out(dec + 'rest/restall.json'), 'ALL', 'MASTERS']),
                           (dec + 'rest', ['taylor.py']), (dec, ['closedV.py'])], []),
        'numeric_system': (['closed_system'],
                           [(dec + 'num', ['sysy.py']), ('id/ibp3', ['exactmom.py'], 'exactmom.log'),
                            (dec + 'num', ['init.py']), (dec + 'num', ['sol.py', '480']),
                            (dec + 'num', ['farfun.py', '256', '8']), (dec + 'num', ['wts.py', '4', '4'])], []),
        'panels': (['numeric_system'],
                   [(dec + 'num', ['pan.py', str(k), '360', '-', '4', num]) for k in range(11)]
                   + [(dec + 'num', ['sysdata.py', num])], ['Num/Panel0.lean', 'Num/Panel0Data.lean', 'Num/Panel0Sol1.lean', 'Num/Panel1.lean', 'Num/Panel10.lean', 'Num/Panel10Data.lean', 'Num/Panel10Sol1.lean', 'Num/Panel10Sol2.lean', 'Num/Panel10Sol3.lean', 'Num/Panel1Data.lean', 'Num/Panel1Sol1.lean', 'Num/Panel2.lean', 'Num/Panel2Data.lean', 'Num/Panel2Sol1.lean', 'Num/Panel2Sol2.lean', 'Num/Panel3.lean', 'Num/Panel3Data.lean', 'Num/Panel3Sol1.lean', 'Num/Panel3Sol2.lean', 'Num/Panel4.lean', 'Num/Panel4Data.lean', 'Num/Panel4Sol1.lean', 'Num/Panel4Sol2.lean', 'Num/Panel4Sol3.lean', 'Num/Panel5.lean', 'Num/Panel5Data.lean', 'Num/Panel5Sol1.lean', 'Num/Panel5Sol2.lean', 'Num/Panel5Sol3.lean', 'Num/Panel6.lean', 'Num/Panel6Data.lean', 'Num/Panel6Sol1.lean', 'Num/Panel6Sol2.lean', 'Num/Panel6Sol3.lean', 'Num/Panel7.lean', 'Num/Panel7Data.lean', 'Num/Panel7Sol1.lean', 'Num/Panel7Sol2.lean', 'Num/Panel7Sol3.lean', 'Num/Panel8.lean', 'Num/Panel8Data.lean', 'Num/Panel8Sol1.lean', 'Num/Panel8Sol2.lean', 'Num/Panel8Sol3.lean', 'Num/Panel9.lean', 'Num/Panel9Data.lean', 'Num/Panel9Sol1.lean', 'Num/Panel9Sol2.lean', 'Num/Panel9Sol3.lean', 'Num/SystemData.lean']),
        'zero_end': (['panels'],
                     [(dec + 'num', ['nf0.py', '0', '96']), (dec + 'num', ['lead0.py', '5']),
                      (dec + 'num', ['gend.py', '0', '5', '82', '33', '25', '384', '5']),
                      (dec + 'num', ['leand.py', '0', num]), (dec + 'num', ['zeroval.py']),
                      (dec + 'num', ['zerogen.py'])], ['Num/ZeroData.lean', 'Num/ZeroKnown.lean', 'Num/ZeroLead.lean', 'Num/ZeroLeadData.lean', 'Num/ZeroNorm.lean', 'Num/ZeroOne0.lean', 'Num/ZeroOne1.lean', 'Num/ZeroOne2.lean', 'Num/ZeroPow.lean', 'Num/ZeroS0.lean', 'Num/ZeroS1.lean', 'Num/ZeroS2.lean', 'Num/ZeroTable.lean', 'Num/ZeroTwo0.lean', 'Num/ZeroTwo1.lean', 'Num/ZeroTwo2.lean', 'Num/ZeroU0.lean', 'Num/ZeroU1.lean']),
        'infinity_end': (['zero_end'],
                         [(dec + 'num', ['nf0.py', '1', '76']),
                          (dec + 'num', ['gend.py', '1', '8', '70', '14', '12', '260', '5']),
                          (dec + 'num', ['leand.py', '1', num])], ['Num/InfinityData.lean', 'Num/InfinityLead.lean', 'Num/InfinityLeadData.lean', 'Num/InfinityNorm.lean', 'Num/InfinityOne0.lean', 'Num/InfinityOne1.lean', 'Num/InfinityOne2.lean', 'Num/InfinityS0.lean', 'Num/InfinityTwo0.lean', 'Num/InfinityTwo1.lean', 'Num/InfinityTwo2.lean', 'Num/InfinityU0.lean']),
        'reduction_rows': (['closed_system'],
                           [(dec + 'red', ['link.py']), (dec + 'red', ['linkemit.py']), (dec + 'red', ['emit.py']),
                            (dec + 'red', ['partgen.py'])], ['Num/RedData.lean', 'Num/RedRel.lean', 'Num/RedRows.lean', 'Num/RedSlopeA.lean', 'Num/RedSlopeB.lean', 'Num/RedSlopeC.lean', 'Num/RedSlopeD.lean', 'Num/RedSumsA.lean', 'Num/RedSumsB.lean', 'Num/RedSystem.lean']),
        'two_loops': (['closed_system', 'start_masters', 'exist'],
                      [(dec + 'word1', ['relTwo.py'], num + '/Rel/SectorsTwo.lean'),
                       (dec + 'word1', ['relTwo.py', '1'], num + '/Rel/SectorsOne.lean'),
                       (dec + 'two1', ['emit2.py', 'certs']), (dec + 'two1', ['emit2.py', 'sectors']),
                       (dec + 'two', ['prod.py']), (dec + 'two1', ['emitProd.py'], num + '/TwoProd.lean'),
                       (dec + 'two1', ['rows.py']), (dec + 'two1', ['emitRows.py'], num + '/TwoRows.lean')],
                      [f'Num/Rel/{n}.lean' for n in ('SectorsOne', 'SectorsTwo', 'SectorsTwoWords', 'TwoCerts', 'TwoMoves')]
                      + ['Num/TwoProd.lean', 'Num/TwoRows.lean']),
        'still': (['closed_system', 'exist'],
                  [(dec + 'rest', ['still.py']),
                   (dec + 'rest', ['genmast.py', num + '/'])],
                  ['Num/Rel/StillCerts*.lean', 'Num/Rel/StillMoves*.lean', 'Num/RestMasters.lean']),
        'start_values': (['closed_system', 'start_masters', 'word_reductions'],
                         [(dec + 'startval', ['cone.py'], out(dec + 'startval/cone.out')),
                          ('repo', ['../' + dec + 'startval/vacuum.py']),
                          (dec + 'startval', ['limtab.py']),
                          ('repo', ['../' + dec + 'startval/limit.py']),
                          ('repo', ['../' + dec + 'startval/restconst.py']),
                          (dec + 'startval', ['emit_wordrow.py', 'lean', *'-32 192 16 -32 96 16 3072 32'.split()]),
                          (dec + 'red', ['zero.py'])],
                         [f'Num/{n}.lean' for n in ('StartVacuum', 'StartLimitData', 'StartLimit', 'RestConstants',
                                                    'StartWords', 'RedZero')]),
        'word_001212': (['words'], [(dec + 'word/split', ['emitSplit.py', '001212'])],
                        [f'Num/{n}001212.lean' for n in ('Word', 'WordCheck', 'WordNum', 'WordSlope')]
                        + ['Num/WordTree001212?.lean']),
    }

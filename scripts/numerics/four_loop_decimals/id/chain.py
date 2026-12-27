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


def indices(work, name):
    with open(work / f'id/dec/pilot/{name}.json') as f:
        return ','.join(str(i) for i in range(len(json.load(f)['certs'])))


def stages(work):
    """name: (needed stages, commands, patterns of the files written)"""
    dec = 'id/dec/'
    out = lambda p: str(work / p)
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
    }

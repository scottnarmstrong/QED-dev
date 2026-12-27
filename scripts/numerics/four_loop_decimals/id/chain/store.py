"""Stores the intermediate results of the chain as tagged JSON (tuples, sets, dictionaries, flint numbers
fractions, polynomials keep their types)."""
import collections, fractions, json
import flint as fl

_POLY = {'fmpz_poly': fl.fmpz_poly, 'fmpq_poly': fl.fmpq_poly}


def _enc(x):
    if x is None or isinstance(x, (bool, str, float)):
        return x
    if type(x) is int:
        return x
    if isinstance(x, list):
        return [_enc(v) for v in x]
    if isinstance(x, tuple):
        return {'T': [_enc(v) for v in x]}
    if isinstance(x, (set, frozenset)):
        return {'S' if isinstance(x, set) else 'F': [_enc(v) for v in x]}
    if isinstance(x, dict):
        kind = {dict: 'D', collections.defaultdict: 'DD', collections.Counter: 'C'}[type(x)]
        extra = [x.default_factory.__name__ if x.default_factory else None] if kind == 'DD' else []
        return {kind: [[_enc(k), _enc(v)] for k, v in x.items()] , **({'f': extra[0]} if extra else {})}
    if isinstance(x, fractions.Fraction):
        return {'R': [str(x.numerator), str(x.denominator)]}
    if isinstance(x, fl.fmpz):
        return {'Z': str(x)}
    if isinstance(x, fl.fmpq):
        return {'Q': [str(x.p), str(x.q)]}
    if isinstance(x, fl.fmpz_poly):
        return {'P': [str(c) for c in x.coeffs()]}
    if isinstance(x, fl.fmpz_mpoly):
        c = x.context()
        return {'M': [list(c.names()), str(c.ordering()).split('.')[-1],
                      [[[int(e) for e in k], str(v)] for k, v in x.to_dict().items()]]}
    raise TypeError(f'cannot store {type(x)}')


def _dec(x):
    if isinstance(x, list):
        return [_dec(v) for v in x]
    if not isinstance(x, dict):
        return x
    if 'T' in x:
        return tuple(_dec(v) for v in x['T'])
    if 'S' in x:
        return {_dec(v) for v in x['S']}
    if 'F' in x:
        return frozenset(_dec(v) for v in x['F'])
    if 'D' in x:
        return {_dec(k): _dec(v) for k, v in x['D']}
    if 'C' in x:
        return collections.Counter({_dec(k): _dec(v) for k, v in x['C']})
    if 'DD' in x:
        factory = {None: None, 'int': int, 'list': list, 'dict': dict, 'set': set}[x['f']]
        return collections.defaultdict(factory, {_dec(k): _dec(v) for k, v in x['DD']})
    if 'R' in x:
        return fractions.Fraction(int(x['R'][0]), int(x['R'][1]))
    if 'Z' in x:
        return fl.fmpz(int(x['Z']))
    if 'Q' in x:
        return fl.fmpq(int(x['Q'][0]), int(x['Q'][1]))
    if 'P' in x:
        return fl.fmpz_poly([int(c) for c in x['P']])
    names, order, terms = x['M']
    ctx = fl.fmpz_mpoly_ctx.get(tuple(names), getattr(fl.Ordering, order.lower()))
    return ctx.from_dict({tuple(k): int(v) for k, v in terms})


def dump(obj, f):
    json.dump(_enc(obj), f, separators=(',', ':'))


def load(f):
    return _dec(json.load(f))

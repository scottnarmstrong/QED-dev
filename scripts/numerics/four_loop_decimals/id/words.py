"""The classes of words with two photons, and their tables `data` from
QED/FourLoop/SetOneD/ElectronTable<word>.lean as (polynomials, atoms, terms)."""
import pathlib
from paths import SRC
from table_checks import read_table, TWO as CL

def _table(w):
    polys,atoms,nu,terms=read_table(pathlib.Path(SRC)/f'ElectronTable{w}.lean')
    return polys,atoms,terms

TB={w:_table(w) for w in CL}

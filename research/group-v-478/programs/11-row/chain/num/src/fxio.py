"""numbers of fx.hpp: 5 words of 64 bits, 256 fractional bits"""
from flint import arb,acb,fmpz; W5=5; SH=arb(2)**256
def enc(x):
    x=(arb(x)*SH).mid().floor() ; k=int(x.unique_fmpz()); assert abs(k)<1<<319,'too large'; return k.to_bytes(40,'little',signed=True)
def dec(b): return arb(int.from_bytes(b,'little',signed=True))/SH

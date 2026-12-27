"""The block of numbers in SetFourA/Num/EvalNumbers.lean: the Bernoulli numbers B_2, ..., B_192 over one
denominator. The rest of that file is written by hand.

usage: write_bernoulli.py OUTPUT_FILE (writes the block only)"""
import sys
sys.set_int_max_str_digits(0)
from fractions import Fraction as F
from math import comb
K=96
B=[F(1)]
for n in range(1,2*K+1):
    B.append(-sum(comb(n+1,k)*B[k] for k in range(n))/(n+1))
D=1
for p in range(2,2*K+2):
    if all(p%q for q in range(2,int(p**.5)+1)):D*=p
L=[abs(B[2*k+2])*D for k in range(K)];assert all(x.denominator==1 for x in L);L=[int(x) for x in L]
T=10**75
def wr(x,ind):
    d=[]
    while x:d.append(x%T);x//=T
    if len(d)==1:return str(d[0])
    return 'joinDigits\n'+ind+'  ['+(',\n'+ind+'   ').join(map(str,reversed(d)))+']'
new='''/-- The number with the given digits in base `10 ^ 75`, the largest first. -/
def joinDigits (l : List ℕ) : ℕ := l.foldl (fun a d => a * 10 ^ 75 + d) 0

/-- The number of Bernoulli numbers in the table. It bounds the precision of the constants. -/
def bernoulliCount : ℕ := %d

/-- The product of the primes up to %d. -/
def bernoulliDenominator : ℕ :=
  %s

/-- The absolute values of the Bernoulli numbers `B_2, B_4, ..., B_%d`, times
`bernoulliDenominator`. -/
def bernoulliNumerators : List ℕ :=
  [%s]

'''%(K,2*K+1,wr(D,'  '),2*K,',\n   '.join(wr(x,'   ') for x in L))
open(sys.argv[1],'w').write(new)

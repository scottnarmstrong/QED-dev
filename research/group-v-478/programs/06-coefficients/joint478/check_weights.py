"""Exercise the integer comparison on the read-only candidate. No production imports."""
from fractions import Fraction
from hashlib import sha256
import io, math, pickle
from pathlib import Path

def get(name, digest):
    b=Path('..',name).read_bytes()
    if sha256(b).hexdigest()!=digest:
        raise ValueError(f'{name} changed')
    return b

class Coefficients(pickle.Unpickler):
    def find_class(self,pkg,name):
        if (pkg,name)!=('fractions','Fraction'):
            raise ValueError((pkg,name))
        return Fraction

coef=Coefficients(io.BytesIO(get('value/w/coef478.pkl',
    '87dc89348646810a4e12b44c205a6007070e9fa31f4023daf40612701b9367bc'))).load()
slot=get('chain/num478/w/link123.txt',
    '28f2c18661805e34308262c145fc9f60586942af329659696f50d7f1f0023f10')
path=list(map(int,get('fourloop/basis/path884.closed',
    'd5c01634921e08c2660c3564845d01130dd7a37dca7d34d55f4e84ea09a28458').split()))
loc=[tuple(map(int,s.split())) for s in slot.splitlines() if not s.startswith(b'#') and s.strip()]
assert len(loc)==283 and len(set(i for j,k,i in loc))==283 and len(path)==857
assert set(coef)==set(range(1,284)) and all(type(q) in (Fraction,int) for q in coef.values())
assert all(j==a and k==path[i]==(109398 if j==211 else 700000+j)
           for a,(j,k,i) in enumerate(loc,1))
den=math.lcm(*(q.denominator for q in coef.values()))
assert den==2083725
s=2**216
x=[0]*857
index=[283]*857
y=[]
for j,k,i in loc:
    x[i]=round(s*coef[j])
    index[i]=j-1
    y.append(int(den*coef[j]))
assert all(Fraction(a,den)==coef[i+1] for i,a in enumerate(y))
diff=max(abs(Fraction(x[i],s)-coef[j]) for j,k,i in loc)
assert diff<Fraction(1,10**64)
def table(name,vals,typ):
    parse='['+',\n'.join('    ['+', '.join(map(str,vals[a:a+20]))+']'
                         for a in range(0,len(vals),20))+']'
    return (f'private def {name} (i : ℕ) : {typ} :=\n'
            f'  let A : List (List {typ}) :=\n    '+parse+'\n'
            '  (A.getD (i / 20) []).getD (i % 20) 0\n\n')

out="""module

import QED.FourLoop.GroupV.OtherFive.JointStart

open QED.FourLoop.GroupV.OtherFive

namespace TestLeadingWeights

"""+table("num",y,'ℤ')+table("init",x,'ℤ')+table("back",index,'ℕ')+"""
private def check : Rounded num 2083725 (10 ^ 64) where
  s := 2 ^ 216
  x i := init i
  index i := back i
  pos := by decide +kernel
  den := by decide +kernel
  precision := by decide +kernel
  support := by decide +kernel
  test := by decide +kernel

theorem rounded_ok {c : ℕ → ℕ → ℚ}
    (h : ∀ j : Fin 283, c j 0 = (num j : ℚ) / 2083725) (i : Fin 857) :
    |check.w i - weight c i| ≤ Rounded.tolerance (10 ^ 64) i :=
  check.weights (by simpa using h) i

theorem one_zero : ∀ j : Fin 283, num j = 0 ↔ j.val = 248 := by decide +kernel

/-- Transposing the exceptional slot 210 with 211 must fail the test. -/
theorem reject_transpose :
    ¬ |check.x (shellSlot 210) * 2083725 - check.s * num 211| * 10 ^ 64 ≤
      check.s * 2083725 := by decide +kernel

/-- Sign reversal must also fail for that slot. -/
theorem reject_sign :
    ¬ |check.x (shellSlot 210) * 2083725 - check.s * (-num 210)| * 10 ^ 64 ≤
      check.s * 2083725 := by decide +kernel

/-- The exceptional slot is far from the other members of its block. -/
theorem exceptional :
    shellSlot 210 = 819 ∧ pathName (shellSlot 210) = 109398 ∧ shellSlot 211 = 696 := by
  decide +kernel

#print axioms rounded_ok
#print axioms one_zero
#print axioms reject_transpose
#print axioms reject_sign
#print axioms exceptional
end TestLeadingWeights
"""
Path('.work/src/CheckWeights478.lean').write_text(out)
print(f'283 proposed coefficients, 857 slots, denominator {den}, 216 fractional bits')
print(f'Largest rounding difference {float(diff):.6g}. Not a check of the Laurent table.')

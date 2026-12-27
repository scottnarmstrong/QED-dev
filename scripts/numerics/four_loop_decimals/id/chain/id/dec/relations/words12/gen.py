"""The words 010212 and 012012: Num/Red/ files with their own move files (variant of wrel.py)."""
import sys,re; w=sys.argv[1]; R='@W@/id/dec/relations/'; sys.path.insert(0,R); sys.dont_write_bytecode=True
s=open('@W@/id/dec/relations/wrel.py').read().split("if __name__=='__main__'")[0]
def rep(a,b):
    global s
    assert a in s,a; s=s.replace(a,b)
if "and T.v[l]]" not in s: rep("if l[0]==k_ and lost(*l)]","if l[0]==k_ and lost(*l) and T.v[l]]")

rep("ST=ROOT+'relations/words/stat/'","ST='@W@/tab/fac/red/stat/%s/'"%w)
rep("['FourLoop.SetOneD.Num.Red.Moves']","['FourLoop.SetOneD.Num.Red.Moves%s']"%w)
rep("open_='open WordMoves\\n\\n'","open_='open Moves%s\\n\\n'"%w)
rep("write(f'Red/Moves{i}'","write(f'Red/Moves%s_{i}'"%w); rep("part {i}'+doc,'WordMoves',f)","part {i}'+doc,'Moves%s',f)"%w)
rep("NUM+'Red/Moves.lean'","NUM+'Red/Moves%s.lean'"%w); rep("Num.Red.Moves{i}","Num.Red.Moves%s_{i}"%w)
rep("of the reductions of the words, each with its finite\ncheck.","of the reduction of the word %s, each with its\nfinite check."%w)
sys.argv=['wrel.py']; exec(compile(s,'wrel','exec'))
one(w); moves()

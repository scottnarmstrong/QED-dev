"""The table lev of FinStep/Lev.lean, the integrals cols of FinStep/Red.lean and the equal labels of AssemblyEqual.lean."""
import sys,pickle,re,collections
from place import *
t=open(W+'FinStep/Lev.lean').read()
lev=[(int(a),int(b),int(c)) for a,b,c in re.findall(r'\((\d+),\s+(\d+),\s+cls(\d+)\)',t)]
kind={int(a):b for a,b in re.findall(r'reduction of the class (\d+) of labels \((.*?)\)',re.sub(r'\s+',' ',t))}
cls={int(m[1]):(int(m[2]),eval(m[3]),eval(m[4])) for m in re.finditer(r'def cls(\d+) : PRow := ⟨(\d+), (\[.*?\]), (\[.*?\])⟩',re.sub(r'\s+',' ',t))}
R=open(W+'FinStep/Red.lean').read(); cols=eval(re.search(r'def cols : List ℕ := (\[.*?\])',R,re.S)[1])
ords=eval(re.search(r'def ords : List ℕ := (\[.*?\])',R,re.S)[1])
e=open(W+'AssemblyEqual.lean').read(); eq=dict((int(a),int(b)) for a,b in re.findall(r'\((\d{9,}),\s+(\d{9,})\)',e))

#!/usr/bin/env python3
"""gen.py : all factors of the products of the six sets that are not whole words, with their host; writes List.lean"""
import re
B = ((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/wt/fl-v3-joined/QED/FourLoop/GroupV/'); D = ((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/ideas/check-count/pm/whole/read2/factors/')
F = {}
for S, n in enumerate(['One', 'Two', 'Three', 'Four', 'Five', 'Six'], 1):
    s = re.sub(r'\s+', ' ', open(B + 'Set' + n + 'Terms.lean').read()); s = s[s.index('def set'):]
    for h, fs in re.findall(r'\((\d+), \(?-?[\d/ ]+\)?, \[((?:[^\[\]]|\[[^\[\]]*\])*)\]\)', s):
        for x in re.findall(r'\.(?:mass|vertex (?:true|false)) \[[\d, ]*\](?: \d+)+', fs):
            if len(re.search(r'\[(.*?)\]', x)[1].split(',')) < 8: F.setdefault((int(h), x), set()).add(S)
rows = ',\n  '.join('(%d, %s, [%s])' % (h, x, ', '.join(map(str, sorted(s)))) for (h, x), s in sorted(F.items()))
# the numbers of the lines: text of TraceLabels/HostData.lean of packed-runs
H = open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/wt/packed-runs/QED/FourLoop/GroupV/TraceLabels/HostData.lean')).read()
defs = re.findall(r'def num \(v : List \(ℕ × ℤ\)\) : ℕ := (.*?)\.getD 0', H, re.S); assert len(defs) == 17
nums = ',\n  '.join('fun v => ' + re.sub(r'\s+', ' ', x) + '.getD 0' for x in defs)
open(D + 'List.lean', 'w').write(f'''import QED.FourLoop.GroupV.TraceLabels.Places
/-! # The electron lines of all factors, from `factorWords`, with the numbers of their lines on the host -/
open QED.FourLoop.GroupV QED.FourLoop.GroupV.Word QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.LineTrace (Point lineNos)
def nums : List (List (ℕ × ℤ) → ℕ) := [{nums}]
/-- host, factor, sets -/
def all : List (Fin 17 × ReadingFactor × List ℕ) := [
  {rows}]
def pt : Point → String | .ph i => toString i | .probe => "*" | .unit => "o" | .kick => "k"
def kind : ReadingFactor → String
  | .mass w j => s!"mass {{w.map Fin.val}} j {{j}}"
  | .vertex b w p j k => s!"{{if b then "pauli" else "charge"}} {{w.map Fin.val}} place {{p}} j {{j}} k {{k}}"
/-- the names in the order of their first appearance -/
def canon (w : List ℕ) : List ℕ := let s := w.eraseDups; w.map fun i => s.idxOf i
def key : ReadingFactor → String
  | .mass w j => s!"mass {{canon (w.map Fin.val)}} j {{j}}"
  | .vertex b w p j k => s!"{{if b then "pauli" else "charge"}} {{canon (w.map Fin.val)}} place {{p}} j {{j}} k {{k}}"
def main1 : IO Unit := do
  let mut keys : List String := []
  let mut out := "# NUMBER | same up to names as KEY | host | sets | factor | lines, as points from first to last (digits photons 0-3, * vertex, o unit point) = numbers of the lines on the host; weight 1 for each line\\n"
  let mut n := 0
  for (h, x, s) in all do
    let k := key x
    unless keys.contains k do keys := keys ++ [k]
    let ls := (factorWords x).map fun v =>
      let v := v.map toLinePoint
      String.join (v.map pt) ++ " = " ++ toString (lineNos ((nums.getD h.val fun _ => 99)) v)
    out := out ++ s!"{{n}} | K{{keys.idxOf k}} | {{h.val}} | {{s}} | {{kind x}} | {{"; ".intercalate ls}}\\n"
    n := n + 1
  IO.FS.writeFile "{D}factors.txt" out
  IO.println s!"factors with host {{n}}, up to names {{keys.length}}"
#eval main1
''')
print(len(F), 'with host and names')

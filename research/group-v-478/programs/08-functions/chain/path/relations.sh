#!/bin/bash
# relations.sh SETFILE OUT : step 6, all relations as polynomials in (h, M), the tables of the maps, codes and seeds, and the needed relations below the cut. Programs, compiled new; command lines from its record.
export QED_WORK="${QED_WORK:-$PWD}"; set -euo pipefail; H="$QED_WORK"; cd $H/plans/v/chain/path; HERE=$PWD; export PATHSET=$(realpath $1) PYTHONDONTWRITEBYTECODE=1; O=$(realpath -m $2)/relations; mkdir -p $O/w $O/bin $O/log; PY="$H/venv/bin/python -B"
eval "$(python3 - <<'P'
import json,os,shlex
C=json.load(open(os.environ['PATHSET'])); r=C['relations']; q=shlex.quote; p=lambda n,v:print('%s=%s'%(n,q(str(v))))
p('F',C['folder']); p('SRC',C['programs']); p('CUT',C['cut_lines']); p('MAP',r['map']); p('TG',r['targets']); p('US',r['used']); p('HO',r['hosts']); p('IT',r['rows_needed']); p('SH',r['shift_of_the_targets']); p('LO',r['smallest_lines']); p('DD',r['d']); p('MS',' '.join(map(str,r['masses']))); p('MT',' '.join(map(str,r['map_masses']))); p('LAB',r['any_label']); p('PTS','\n'.join('%d %d'%tuple(x) for x in r['points'])); p('NT',r['threads'])
P
)"
cd $O; for x in $MAP $US $HO $IT; do [ -L $x ] || ln -s $F$x $x; done
t0=$(date +%s); say(){ echo "$1 $(($(date +%s)-t0)) s"; }; off(){ $H/bin/off "$@"; }
c(){ [ -x bin/$1 ] || g++ -std=c++17 "${@:3}" $SRC/$2 -o bin/$1; }
c dump dump.cpp -O2 -march=native -pthread -DMODP; c dumpc dumpc.cpp -O2 -pthread -DMODP; c polysys polysys.cpp -O2; c gridrow gridrow.cpp -O3 -march=native -pthread -DCC=1; c grid grid.cpp -O3 -march=native -pthread -DCC=1; say compiled
awk -v s=$SH '{$1=$1+s; print}' $F$TG > w/targets.d
MVAL=7 off bin/dump $MAP $US w/targets.d w/n7 1 0 0 $DD $LO > log/labels 2>&1; say labels
a=(); for m in $MS; do MVAL=$m off bin/dump $MAP $US w/targets.d w/ps$m 1 0 0 $DD $LO > log/mass$m 2>&1; a+=($m w/ps$m); done; say "values at $(wc -w <<< "$MS") masses"
ls w/ps* > log/files; off bin/polysys w/n7.poly "${a[@]}" > log/polysys 2>&1; say polynomials
for m in $MT; do TOUT=w/T.$m MVAL=$m off bin/dumpc $MAP $US w/targets.d w/tyc 1 0 0 $DD $LO > log/map$m 2>&1; done; say maps
PYTHONPATH=$SRC off $PY $SRC/codes.py > log/codes 2>&1; say "codes: $(tail -1 log/codes)"
echo "L $LAB" > w/one.items; echo "$PTS" > w/tt.pt
NOHID=1 PIVOUT=w/pivfull.txt off bin/gridrow w/n7.poly w/n7.lab 12 w/one.items w/tt.pt w/tt $NT > log/pivots 2>&1; say pivots
PIVF=w/pivfull.txt NOHID=1 RESID=1 off bin/grid w/n7.poly w/n7.lab $CUT $IT w/tt.pt w/ttr $NT > log/rows 2>&1; say "coefficients of the rows at the cut"
off $PY $HERE/need.py > log/need 2>&1; say "$(tail -1 log/need)"
python3 - <<'P'
import json,os,hashlib,sys
C=json.load(open(os.environ['PATHSET'])); h=lambda f:hashlib.sha256(open(f,'rb').read()).hexdigest(); bad=0
for x in C.get('compare_relations',[]): a,b=h(x),h(C['folder']+x); bad+=a!=b; print('equal' if a==b else 'DIFFERENT',a[:16],x)
sys.exit(bool(bad))
P

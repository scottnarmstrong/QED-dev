#!/bin/bash
# first.sh SETFILE OUT : functions, rows, plan, closure from the settings; then the comparison with the files of the folder of the set (lines without #, sha256), if the settings name some
export QED_WORK="${QED_WORK:-$PWD}"; set -eu; H="$QED_WORK"; cd $H/plans/v/chain/path; export PATHSET=$(realpath $1) PATH_OUT=$(realpath -m $2) PYTHONDONTWRITEBYTECODE=1; mkdir -p $PATH_OUT/first/log
for s in functions rows plan closure; do t=$(date +%s); $H/bin/off $H/venv/bin/python -B $s.py > $PATH_OUT/first/log/$s 2>&1 || { echo "FAILED $s"; tail -5 $PATH_OUT/first/log/$s; exit 1; }; echo "$s $(($(date +%s)-t)) s: $(tail -1 $PATH_OUT/first/log/$s)"; done
python3 - <<'P'
import json,os,hashlib
C=json.load(open(os.environ['PATHSET'])); h=lambda f:hashlib.sha256(b''.join(l for l in open(f,'rb') if l[:1]!=b'#')).hexdigest()
bad=0
for x in C.get('compare',[]): a,b=h(os.environ['PATH_OUT']+'/first/'+x),h(C['folder']+x); bad+=a!=b; print('equal' if a==b else 'DIFFERENT',a[:16],x)
raise SystemExit(bool(bad))
P

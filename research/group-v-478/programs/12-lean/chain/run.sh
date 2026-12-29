#!/bin/bash
# run.sh SETFILE OUT : all files of both rows, from the raw numbers of the set. Each step under a memory limit; the first error stops the chain.
export QED_WORK="${QED_WORK:-$PWD}"; set -eu; H="$QED_WORK"; cd $H/plans/v/chain; export ROWSET=$(realpath $1) ROWS_OUT=$(realpath -m $2) PYTHONDONTWRITEBYTECODE=1; mkdir -p $ROWS_OUT; PY=$H/plans/ivbcd/e1/conv/py
[ -x $PY ] || PY=$H/venv/bin/python
get(){ python3 -c "import json;r=json.load(open('$ROWSET'))['rows']['$1'];print($2)"; }
p(){ local l=$1; shift; local t=$(date +%s.%N); $H/bin/$l $PY "$@" > $ROWS_OUT/work/$(echo $* | tr ' /' '__').log 2>&1 || { echo "FAILED $*"; tail -5 $ROWS_OUT/work/$(echo $* | tr ' /' '__').log; exit 1; }; echo "$* $(python3 -c "import time;print('%.0f s'%(time.time()-$t))")"; }
mkdir -p $ROWS_OUT/work
for x in "A below" "B above"; do set -- $x; s=$(get $2 "r['system']"); p off gen.py $s $(get $2 "r['pairs']") $ROWS_OUT/work/rows_$1; p off steps.py $s $1 "$(get $2 "','.join(map(str,r['step_cuts']))")"; p off change.py $s $1 $(get $2 "r['change_block']"); done
p offs pathsystem.py; p offs matrix.py; p offs derive.py; p offs closing.py; p offs rownum.py
for r in ${ONLY:-below above}; do p offs legs.py $r system; n=$(get $r "len(r['legs'])"); for k in $(seq 0 $((n-1))); do p offs legs.py $r leg $k; done; for w in columns joints row; do p offs row.py $w $r; done; p offs ends.py $r; done
p offs closerows.py; p offs pathfiles.py; p offs joint_files.py; p offs value_files.py

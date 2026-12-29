#!/bin/bash
# run_smallv.sh SETFILE OUT : all steps of smallv.py; finished primes are not made again
export QED_WORK="${QED_WORK:-$PWD}"; set -eu; H="$QED_WORK"; cd $H/plans/v/chain/path; export PATHSET=$(realpath $1) PATH_OUT=$(realpath -m $2) PYTHONDONTWRITEBYTECODE=1; mkdir -p $PATH_OUT/smallv; n=$(python3 -c "import json;print(json.load(open('$PATHSET'))['small_v']['primes'])")
p(){ $H/bin/off $H/venv/bin/python -B smallv.py "$@" > $PATH_OUT/smallv/log.$(echo $* | tr ' ' _) 2>&1 || { echo "FAILED $*"; tail -5 $PATH_OUT/smallv/log.$(echo $* | tr ' ' _); exit 1; }; tail -2 $PATH_OUT/smallv/log.$(echo $* | tr ' ' _); }
p rows; p lattice; p degrees; p pick; for i in $(seq 0 $((n-1))); do [ -s $PATH_OUT/smallv/values$i.pkl ] || p values $i; done; p lift; p products; p check

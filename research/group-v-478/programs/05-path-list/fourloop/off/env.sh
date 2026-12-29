# common settings; D = this folder. bin/off sets the lowest priority and the hard memory limit
export QED_WORK="${QED_WORK:-$PWD}"; cd "$(dirname "$(readlink -f "$0")")"; D=$PWD; H="$QED_WORK"; PY=$H/venv/bin/python; NT=${NT:-12}; MEM=${MEM:-34G}; M=83/71; dpt=137814509545314243; R="0 0 0,0,0,1,1,1,0,1"; mkdir -p w log
export PYTHONDONTWRITEBYTECODE=1
say(){ echo "$(date +%H:%M:%S) $*"; }; off(){ OFF_MEM=$MEM $H/bin/off /usr/bin/time -f "%e s wall %U s cpu %M KB" "$@"; }
run(){ mkdir -p w/run_$1; echo "1 $dpt $M" > w/run_$1/a.pt; cp $2 w/run_$1/allowed.txt; : > w/run_$1/none.d; cd w/run_$1; }   # joint and dep read a.pt and allowed.txt in their folder

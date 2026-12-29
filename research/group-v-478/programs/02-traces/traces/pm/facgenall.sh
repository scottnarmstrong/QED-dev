#!/usr/bin/env bash
# facgenall.sh : the files Runs<part>, Lines<part> of the factors, one process; fac/PART.log ends in OK and the md5 of both files; facfile.py stops if a factor differs from ct.tr
export QED_WORK="${QED_WORK:-$PWD}"; cd "$QED_WORK"/plans/v/traces/pm; mkdir -p text/fac; W="$QED_WORK"/wt/packed-runs; D=$W/QED/FourLoop/GroupV/FactorRuns
md() { cat "$D/Runs$1.lean" "$D/Lines$1.lean" 2>/dev/null | md5sum | cut -c1-32; }
while read -r p l; do [ "$(tail -1 text/fac/$p.log 2>/dev/null)" = "TESTED $(md $p)" ] && continue
 "$QED_WORK"/bin/off "$QED_WORK"/venv/bin/python facfile.py "$W" "$p" $l > "text/fac/$p.log" 2>&1 || { echo "part $p FAILED"; tail -2 "text/fac/$p.log"; exit 1; }
 [ "$(grep -c "ratio \['1/" "text/fac/$p.log")" = "$(wc -w <<< "$l")" ] && [ "$(wc -l < "$D/Runs$p.lean")" -lt 10000 ] || { echo "part $p not complete"; exit 1; }; echo "TESTED $(md $p)" >> "text/fac/$p.log"; echo "$(date +%H:%M:%S) part $p $(grep '^OK' text/fac/$p.log), $(wc -l < "$D/Runs$p.lean") lines, $(du -m "$D/Runs$p.lean" | cut -f1) MB"
done < facparts.lst; echo "END factor texts: $(cat text/fac/*.log | grep -c ^TESTED) of $(wc -l < facparts.lst) parts"

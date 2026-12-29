#!/usr/bin/env bash
# termsall.sh SET : the files Terms01, Terms02, ... of a set, ten words each, in the order of the numbers
export QED_WORK="${QED_WORK:-$PWD}"; cd "$QED_WORK"/plans/v/traces/pm; i=0
cut -d' ' -f1 "set$1.lst" | sort | xargs -n10 | while read -r l; do i=$((i+1)); "$QED_WORK"/venv/bin/python terms.py "$QED_WORK"/wt/packed-runs "$1" "$(printf %02d $i)" $l; done

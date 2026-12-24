#!/bin/zsh
cd ${0:h}
print -l "v_2at 0.55 1e-8 1 0" "v_2at 0.45 1e-8 1 0.5" "v_2at 0.38 1e-8 1 0" "v_2at 0.6 1e-10 0 0.4" "v_2at 0.5 1e-10 0 0" "v_2at 0.5 1e-9 2 0" "v_2ap 0.45 1e-8 1 0" "v_2ap 0.5 1e-9 0 0" | xargs -P5 -I{} sh -c 'echo "{} | $(./{})" >> val_2a_fine.txt'
echo done >> val_2a_fine.txt

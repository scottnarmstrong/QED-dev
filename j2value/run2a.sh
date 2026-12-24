#!/bin/zsh
cd ${0:h}
print -l "v_2at 0.8 1e-8 0 0" "v_2at 0.7 1e-8 0 0.5" "v_2at 0.6 1e-8 0 0" "v_2at 0.5 1e-8 0 0.2" "v_2at 0.7 1e-8 1 0.5" "v_2at 0.6 1e-8 2 0.3" "v_2at 0.6 1e-9 0 0 25" "v_2at 0.6 1e-9 0 0 32" "w_2at 0.8 1e-8 0 0" "w_2at 0.7 1e-8 1 0" "v_2ap 0.7 1e-8 0 0" "v_2ap 0.6 1e-8 1 0.4" | xargs -P5 -I{} sh -c 'echo "{} | $(./{})" >> val_2a_full.txt'
echo done >> val_2a_full.txt

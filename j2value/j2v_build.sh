#!/bin/zsh
cd ${0:h}; SDK=$(xcrun --show-sdk-path)
for k in 2bp 2ap 2bt 2at; do c++ -O3 -std=c++17 -isysroot $SDK -I$SDK/usr/include/c++/v1 -DHDR="\"dens_$k.h\"" -o v_$k j2v.cpp 2>&1 | grep error; c++ -O3 -std=c++17 -isysroot $SDK -I$SDK/usr/include/c++/v1 -DREAL=dd -DHDR="\"dens_$k.h\"" -o w_$k j2v.cpp 2>&1 | grep error; done

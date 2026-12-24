#!/bin/sh
# builds ./idd: integ4 that reads lines "Z weight value x1..xN" from stdin and prints weight*density (used by ddcmp.py)
sed 's/int lg=atoi(v\[2\]);/if(1){std::string s;D ww,tt;while(cin>>s>>ww>>tt){D x[8];for(int i=0;i<NL;i++)cin>>x[i];printf("%.12e\\n",ww*total(x));}return 0;} int lg=atoi(v[2]);/' integ4.cpp > idd.cpp
${CXX:-c++} -O3 -std=c++17 -ffp-contract=off $CXXFLAGS -o idd idd.cpp

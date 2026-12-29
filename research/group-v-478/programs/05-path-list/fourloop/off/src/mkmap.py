"""mkmap.py M OUT: hosts.map with electron mass^2 M (p^2=-1), so z=1/M"""
import sys
o=open(sys.argv[2],'w')
for i,l in enumerate(open('w/hosts.map')):
    t=l.split()
    if len(t)==11 and ':' in t[0]: l=' '.join(x if x=='0:0' else sys.argv[1]+':1' for x in t)+'\n'
    o.write(l)

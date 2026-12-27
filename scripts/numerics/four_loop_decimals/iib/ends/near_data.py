"""end_data.py for the end s = 0 with a Taylor polynomial of degree LT - 1 of the logarithm.  usage: near_data.py N N0 K0 TS TU LT   Writes end_1.pkl."""
import sys,os
LT=int(sys.argv[6]);t=open('end_data.py').read()
a="range(1,N+20)";assert t.count(a)==1;t=t.replace(a,"range(1,LT)");a="cg=0\nfrom math import gcd";os.environ['SAVE']='end_1.pkl';os.environ['CLASS']='1'
sys.argv=['gen2','1','6']+sys.argv[1:6];exec(t)

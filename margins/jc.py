from forest import *
f=Fam('j')
A=UVel(f,(2,5));B=UVel(f,(1,2,4,5));C=IRel(f,(0,),(3,));D=IRel(f,(0,1),(3,4))
UV=[(),(B,),(A,),(B,A)]; Cs=[(C,),(B,C),(A,C),(B,A,C)]
if sys.argv[1]=='C': study(f,None,UV+Cs,'UV+C')
else: study(f,None,UV+Cs+[(D,),(A,D),(C,D),(A,C,D)],'UV+C+D')

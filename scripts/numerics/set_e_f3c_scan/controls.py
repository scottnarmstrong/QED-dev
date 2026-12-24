"""Quick check of rays.py on the two critical rays and three others: with all terms the margin is >= 1; without P
(or without Q) it is 0 on that block's ray. usage: controls.py pickle terms"""
import sys,rays
W=[(0,1,1,0,1,1,1,1),(1,1,0,1,1,1,1,0),(0,0,1,0,0,0,0,0),(0,0,1,0,0,1,1,1),(1,1,1,1,1,1,1,1)]
rays.init(sys.argv[1],sys.argv[2],7)
print(sys.argv[1],sys.argv[2],[rays.job(w)[0] for w in W],flush=True)

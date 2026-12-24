import json,sys
sys.argv=['marg.py','j22b','4','none']
import re; s=open('marg.py').read().replace("os.path.abspath(__file__)","os.path.abspath('marg.py')"); exec(s[:s.index("t0=time.time()\nif mode=='list'")])
for w in [(1,1,1,1),(0,1,0,1),(1,0,1,0),(-1,0,-1,0),(-2,0,-1,0),(0,-2,0,-1),(-2,-2,-1,-1),(2,0,1,0),(-1,-1,-1,-1)]: print(w,'bare order',mn(MRG(w,BARE)),'full',mn(MRG(w)))

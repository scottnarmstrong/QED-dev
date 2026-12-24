import re
s=open('../dr_val.py').read()
s=s.replace("    J1=lambda n:","    print('d',nstr(d,5),'IBP J22',nstr(I(lab['J22']),12),'J31',nstr(I(lab['J31']),12)); return\n    J1=lambda n:",1)
import sys; sys.argv=['x','39/10','41/10']; exec(s)

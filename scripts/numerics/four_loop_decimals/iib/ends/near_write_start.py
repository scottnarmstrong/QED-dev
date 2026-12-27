"""Writes TwinEndNearStart.lean with end_write_start.py.  usage: near_write_start.py P Q TEFF"""
import sys
import os
t=open('end_write_start.py').read()
def rp(a,b):
    global t
    assert a in t,a;t=t.replace(a,b)
rp("data2_0.pkl","data2_1.pkl");rp("Z_0_10.pkl","Z_1_6.pkl");rp("weights.pkl','rb'))[0]","weights.pkl','rb'))[13]");rp("start_0.pkl","start_1.pkl")
rp("TwinEndFar","TwinEndNear");rp("EndFar","EndNear");rp("at infinity","`u = 1`");rp("`u = 1 / 1024`","`u = 63 / 64`")
sys.argv=['x']+sys.argv[1:4]+[os.environ['OUT_ROOT']+'/QED/FourLoop/SetTwoB/TwinEndNearStart.lean'];exec(t)

import os,sys,json; W='../../sharp'; os.chdir(W); sys.path.insert(0,W); sys.dont_write_bytecode=True
X=sys.argv[1]; so=sys.stdout; sys.stdout=open(os.devnull,'w'); sys.argv=['scan.py',X,'1','0/1']
src=open('scan.py').read(); exec(compile(src[:src.index("t0=time.time(); ps,specs")],'scan','exec')); sys.stdout=so
json.dump([dict(f=[x.name for x in t],parts=[[k,[[a,sorted(b)] for a,b in s]] for k,s in parts(t)],blocks=[sorted(b) for b in blocks(f,t)]) for t in fo],sys.stdout)

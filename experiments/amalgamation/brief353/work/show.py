import sys, json, functools
sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/separation'); sys.path.insert(0,'/home/user/mordor/experiments/separation')
from verify345 import ctx
M=json.load(open(sys.argv[1]))
if isinstance(M,list): M=M[int(sys.argv[2]) if len(sys.argv)>2 else 0]
if isinstance(M['F'],str): M['F']=json.loads(M['F'])
c=ctx(M); L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];n=c['n'];A=c['A'];B=c['B'];top=c['top']
print('n',n,'H',c['H'],'k',k,'world',c['world'],'df',c['df'])
for i in range(k+2): print('R',i,sorted(R[i]))
print('heights',{x:h[x] for x in range(n)})
print('covers_dn',{x:L.covers_dn[x] for x in range(n)})
good=lambda g: le[g][A[g]] or g in c['desc'](g)
for x in range(n):
  if x in R[k]:
    d=c['desc'](x); lam=c['lam'](x)
    print('row',x,'h',h[x],'a',A[x],'b',B[x],'desc',d[:8],'lam',lam,'F(x,lam)',F[x][lam],'good',good(x),'inRk-1',x in R[k-1])
print('b of late', {y:B[y] for y in R[k] if h[y]>k})

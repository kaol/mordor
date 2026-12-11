# samples only: load stored W(k)+DiagFree models (as in direct352/anat352.py), dedup, cache to pool.json
import sys, json, glob
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation')
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
seen=set(); out=[]
fs=[f for f in glob.glob('/home/user/mordor/experiments/amalgamation/**/*.json', recursive=True) if '/bank/' not in f]
for fn in fs:
    try: D=json.load(open(fn))
    except Exception: continue
    if isinstance(D,dict): D=[D]
    if not isinstance(D,list): continue
    for M in D:
        if not isinstance(M,dict) or 'F' not in M or 'sets' not in M or M.get('k',0)<2: continue
        key=(tuple(M['sets']),str(M['F']),M['k'])
        if key in seen: continue
        seen.add(key)
        try: c=ctx(M)
        except Exception: continue
        if not (c['world'] and c['df']): continue
        out.append({'sets':M['sets'],'F':M['F'],'k':M['k'],'src':fn.split('amalgamation/')[1]})
json.dump(out,open('pool.json','w'))
print(len(out))

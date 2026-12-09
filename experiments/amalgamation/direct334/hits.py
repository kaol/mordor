import json, re
out = []
for k in range(3):
    lat = json.load(open(f'roomy11_{k}.json'))
    for line in open(f'r_scr_{k}.txt'):
        mm = re.match(r'  #(\d+) .*STWv:SAT', line)
        if mm: out.append(lat[int(mm.group(1))])
json.dump(out, open('hits.json', 'w')); print(len(out), [(x['src'], x['n'], x['w']) for x in out])

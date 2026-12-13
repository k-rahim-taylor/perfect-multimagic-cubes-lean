import sys
lines=open(sys.argv[1]).read().split('\n'); hdr=lines[0].split(); n=int(hdr[1]); R=n-1
cells={}
for l in lines[1:]:
    if not l.strip(): continue
    q,r,v=map(int,l.split()); assert (q,r) not in cells; cells[(q,r)]=v
want={(q,r) for q in range(-R,R+1) for r in range(-R,R+1) if abs(q+r)<=R}
assert set(cells)==want, "cell set"
N=3*n*n-3*n+1; vals=sorted(cells.values()); assert vals==list(range(vals[0],vals[0]+N)), "consecutive"
rows={}
for (q,r),v in cells.items():
    for key in (('r',r),('q',q),('s',q+r)): rows[key]=rows.get(key,0)+v
sums=set(rows.values())
print(f"order {n}: {N} cells, values {vals[0]}..{vals[-1]}, {len(rows)} rows, row sums {sorted(sums)} ->", "MAGIC" if len(sums)==1 else "NOT MAGIC")

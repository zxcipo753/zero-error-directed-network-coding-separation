import re
from pathlib import Path
root=Path(__file__).parent/'ZeroErrorNetCoding93'
raw=(root/'SpecDefs.lean').read_text()
def unwrap(s):
 return s[1:-1] if s.startswith('(') else s
def part(n):
 return raw.split('\ndef '+n+' ',1)[1].split('\n\n',1)[0]
def table(n):
 out={}
 for row in part(n).splitlines()[1:]:
  inputs,output=row.split(' => ')
  for e in re.findall(r'\| \.(\w+)',inputs):
   assert e not in out
   out[e]=output
 return out
b=dict(C=24,X=12,Y=12,K=24);u=dict(A=26,B=24,U=12,V=21,W=24)
assert table('srcCap')=={s:str(c) for s,c in b.items()}
assert table('bnCap')=={s:str(c) for s,c in u.items()}
expected={}
for E,S in zip('ABUVW',['CX','CY','CXY','XY','CXYK']):
 for s in S:expected['s'+s+'_p'+E]=('.src .'+s,'.pNode .'+E,'srcCap .'+s)
 expected['bn'+E]=('.pNode .'+E,'.qNode .'+E,'bnCap .'+E)
for t,obs,dem in zip(['T','T_X','T_Y','T_C','L_A','L_B','L_C'],['AB','WCYK','WCXK','WXYK','WAU','WBU','WCV'],['CXY','X','Y','C','K','K','K']):
 assert table('SinkDemand')[t]==' × '.join('M .'+s for s in dem)
 assert table('trueDemand')[t]==((', '.join('msg .'+s for s in dem)).join(['(',')']) if t=='T' else 'msg .'+dem)
 for o in obs:
  e=('s' if o in b else 'q')+o+'_'+t.replace('_','')
  expected[e]=(('.src .' if o in b else '.qNode .')+o,'.sink .'+t,('srcCap .' if o in b else 'bnCap .')+o)
src,dst,cap=[table(x) for x in ['edgeSrc','edgeDst','edgeCap']]
assert set(src)==set(dst)==set(cap)==set(expected) and len(expected)==41
assert {e:(src[e],dst[e],cap[e]) for e in src}==expected
def count(g):
 levels={}
 while True:
  cp=levels.copy()
  for x,y,c in g.values():
   levels.setdefault(x,0);levels[y]=max(levels.get(y,0),levels[x]+1)
  if cp==levels:break
  assert max(levels.values())<100
 print(len(levels),len(g),max(levels.values()),sum(c for _,_,c in g.values()))
 return len(levels),len(g),max(levels.values())
g={e:(x,y,{**b,**u}[c[-1]]) for e,(x,y,c) in expected.items()}
assert count(g)==(21,41,3)
assert sum(c for x,y,c in g.values())==804
unit={}
for e,(x,y,c) in g.items():
 for j in range(c):unit[e,j,0]=(x,(e,j),1);unit[e,j,1]=((e,j),y,1)
assert count(unit)==(825,1608,6)
d={e:('.rNode' if x=='.src .X' else x,y,c) for e,(x,y,c) in g.items()}
d.update(sX_r=('.src .X','.rNode',12),sX_g=('.src .X','.gNode',12),sY_g=('.src .Y','.gNode',12))
assert count(d)==(23,44,4)
a={**d,'g_r':('.gNode','.rNode',0)}
assert count(a)==(23,45,5)
for n in ['sX_g','sX_r','sY_g']:
 for k,o in enumerate(['delEdgeSrc','delEdgeDst','delEdgeCap']):
  assert table(o)[n]==str(a[n][k])
for label,L in [('evalEdge',g),('evalDelEdge',d),('evalAugEdge',a)]:
 txt=part(label)
 def nm(q):
  if label=='evalEdge':return '.'+q
  if label=='evalDelEdge':return '(.old .'+q+')' if q in g else '.'+q
  if q in g:return '(.ofDel (.old .'+q+'))'
  if q=='g_r':return '.g_r'
  return '(.ofDel .'+q+')'
 for q,(x,y,c) in L.items():
  e=nm(q)
  lhs=e if label=='evalAugEdge' or q not in g or label=='evalEdge' else e[1:-1]
  if label=='evalAugEdge' and e.startswith('('):lhs=e[1:-1]
  if x.startswith('.src'):rhs='code.enc '+e+' (msg .'+x[-1]+')'
  elif x=='.rNode':rhs='code.enc '+e+' rIn'
  elif x=='.gNode':rhs='code.enc '+e+' gIn'
  elif x.startswith('.pNode'):rhs=label[:-4]+'Bn code msg .'+x[-1]
  else:rhs='code.enc '+e+' (fun ⟨e, he⟩ => match e, he with | '+unwrap(nm('bn'+x[-1]))+', _ => '+label[:-4]+'Bn code msg .'+x[-1]+')'
  assert '| '+lhs+' => '+rhs in txt,(label,q,lhs,rhs)
 print(label,'exact edge evaluation rows',len(L))
print('PASS')

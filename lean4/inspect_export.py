"""Check the theorem inventory and the complete export independently of Lean."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import lzma
import re

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
P = Path
allowed = {'Classical.choice','propext','Quot.sound'}
modules = {'.'.join(p.with_suffix('').parts)
           for root in ['ZeroErrorNetCoding93','L275']
           for p in [P(root+'.lean'), *P(root).glob('*.lean')]}
for m in modules:
    text = P(m.replace('.','/')+'.lean').read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|partial|native_decide|sorryAx|extern|implemented_by)\b', text), m
log = P('logs/Audit.log').read_text()
statements = P('logs/Statements.log').read_text()
prints = re.findall(r'^#print axioms (\S+)',P('Audit.lean').read_text(),re.M)
for name in prints:
    assert name in statements, name
    match = re.search("'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
    assert match, name
    if match[1]:
        assert {s.strip() for s in match[1].split(',')} <= allowed
checker = P('logs/leanchecker.log').read_text()
assert modules == set(re.findall(r'^replaying (\S+)$',checker,re.M))
assert 'kernel accepts' in P('logs/paranoid.log').read_text()
assert 'Build completed successfully' in P('logs/build.log').read_text()
for f in ['build','Audit','Statements','leanchecker','paranoid','nanoda']:
    assert not re.search(r'(?im)^(error|warning):',P('logs/'+f+'.log').read_text())
inventory = {}
for row in log.splitlines():
    if row.startswith('DECL '):
        _,mod,tag,priv,n,axs = row.split(' ',5)
        assert mod in modules
        assert set(axs.split(',')) - {''} <= allowed
        if n in inventory:
            assert inventory[n] == (tag,priv,axs)
        inventory[n] = (tag,priv,axs)
assert set(inventory) == set(P('logs/roots.txt').read_text().splitlines())
assert set(prints) <= set(inventory)
source='\n'.join(P(m.replace('.','/')+'.lean').read_text() for m in sorted(modules))
bindings = re.findall(r'^theorem (\w+)_rfl : (?:SpecGate\.)?\1 =\n  \((.*?)\) := rfl',source,re.M|re.S)
assert len(bindings)==16, len(bindings)
for k,rhs in bindings:
    lhs=source.split('def '+k+' : Prop :=\n',1)[1].split('\n\n',1)[0].strip()
    assert lhs==rhs,k
archive=P('L275.ndjson.xz')
assert hashlib.sha256(archive.read_bytes()).hexdigest()==P('logs/compressed.sha256').read_text().split()[0]
digest=hashlib.sha256()
raw_size=0
names={0:''}
counts=Counter()
exported=set()
axioms=set()
with lzma.open(archive,'rb') as stream:
    for line,b in enumerate(stream,1):
        digest.update(b)
        raw_size+=len(b)
        if b'"ie":' in b or b'"il":' in b:
            continue
        r=json.loads(b)
        if 'in' in r:
            p=r.get('str') or r['num']
            base=names[p['pre']]
            names[r['in']]=(base+'.' if base else '')+str(p.get('str',p.get('i')))
            continue
        if 'meta' in r:
            assert line==1 and r['meta']['lean']['version']=='4.35.0'
            continue
        ((t,rec),)=r.items()
        for tag,decls in (rec.items() if t=='inductive' else [(t,[rec])]):
            for decl in decls:
                name=names[decl['name']]
                counts[tag]+=1
                if tag=='axiom':
                    axioms.add(name)
                if tag in {'def','thm','opaque'}:
                    assert 'value' in decl and 'type' in decl
                if name in inventory:
                    assert inventory[name][0]==tag and name not in exported
                    exported.add(name)
assert digest.hexdigest()==P('logs/raw.sha256').read_text().split()[0]
assert exported==set(inventory), sorted(set(inventory)-exported)[:20]
assert axioms==allowed
assert f'Checked {sum(counts.values())} declarations with no errors' in P('logs/nanoda.log').read_text()
print(json.dumps(dict(modules=len(modules), print_axioms=len(prints), readbacks=len(bindings),
    compiled_constants=len(inventory), exported_constants=len(exported),
    project_theorems=sum(t=='thm' for t,_,_ in inventory.values()),
    axioms=sorted(axioms), ndjson_lines=line, raw_bytes=raw_size, raw_sha256=digest.hexdigest(),
    archive_bytes=archive.stat().st_size, declarations=counts, total=sum(counts.values())),indent=2))

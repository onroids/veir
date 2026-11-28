#!/usr/bin/env python3
"""Read-only old-provider check; never invokes Lake, downloads, or writes donor caches."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys
A=Path(__file__).resolve().parent.parent
if len(sys.argv)!=2:raise SystemExit('Usage: python3 Audit/check-old.py OLD_CHECKOUT')
O=Path(sys.argv[1]).resolve();base='83662200deda40eddda93ad8c01f182c37ec0658'
def git(*args):return subprocess.check_output(['git',*args],cwd=O,text=True).strip()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert git('rev-parse','HEAD')==base and not git('status','--porcelain')
for name in ['lean-toolchain','lake-manifest.json']:assert sha(A/name)==sha(O/name)
tool=(A/'lean-toolchain').read_text().strip().replace('/','--').replace(':','---')
lean=Path(os.environ.get('LEAN_BIN',str(Path.home()/'.elan/toolchains'/tool/'bin/lean')))
assert lean.is_file(),'Set LEAN_BIN to the already installed matching compiler; this script does not download it.'
roots=[O,O/'ExArray',O/'lean-ctrees',O/'.lake/packages/Coinductive'];pins={};sources={};seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);rel=Path(name.replace('.','/')+'.lean');found=[r for r in roots if (r/rel).is_file()]
 if not found:
  assert name.split('.')[0] in ['Init','Lean','Std','Lake'],name
  return
 assert len(found)==1;root=found[0];src=root/rel;sources[str(src)]=sha(src)
 stem=root/'.lake/build/lib/lean'/name.replace('.','/');assert stem.with_suffix('.olean').is_file(),f'Build old Veir.Parser.LLVM.Importer first: {name}'
 for obj in stem.parent.glob(stem.name+'.*'):
  if obj.is_file():pins[str(obj)]={'sha256':sha(obj),'mtime_ns':obj.stat().st_mtime_ns}
 for dep in re.findall(r'^(?:(?:public|private|meta) )*import (?:all )?([\w.]+)',src.read_text(),re.M):visit(dep)
visit('Veir.Parser.LLVM.Importer')
out=A/'.lake/audit-old';out.mkdir(parents=True,exist_ok=True)
(out/'CACHEDIR.TAG').write_text('Signature: 8a477f597d28d172789f06886806bc55\n# Regenerable old-version audit outputs; run Audit/check-old.py OLD_CHECKOUT.\n')
env={**os.environ,'LEAN_PATH':':'.join(map(str,[out]+[r/'.lake/build/lib/lean' for r in roots]))}
modules=['Audit.SharedValidation.Frozen','Audit.SharedValidation.Effects','Audit.SharedValidation.Reference','Audit.Support','Audit.OldSide.OldLinks','Audit.OldSide.Checks'];results=[]
for name in modules:
 stem=name.replace('.','/');src=A/(stem+'.lean');obj=out/(stem+'.olean');obj.parent.mkdir(parents=True,exist_ok=True);log=out/(name+'.log')
 with log.open('w') as f:r=subprocess.run([str(lean),'-R',str(A),'-o',str(obj),str(src)],cwd=A,env=env,stdout=f,stderr=subprocess.STDOUT)
 text=log.read_text()
 if r.returncode or re.search(r'error:|warning:|sorryAx',text):raise SystemExit(text)
 for ax in re.findall(r'depends on axioms: \[([^\]]*)\]',text):
  assert set(ax.replace('\n','').replace(' ','').split(','))<={'propext','Classical.choice','Quot.sound',''}
 results.append({'module':name,'source_sha256':sha(src),'object_sha256':sha(obj),'log_sha256':sha(log)});print('PASS',name,flush=True)
for path,h in sources.items():assert sha(Path(path))==h
for path,row in pins.items():assert sha(Path(path))==row['sha256'] and Path(path).stat().st_mtime_ns==row['mtime_ns']
record={'status':'passed','old_revision':base,'modules':results,'provider_sources':sources,'provider_objects':pins,'provider_unchanged':True,'compiler':str(lean)}
(out/'result.json').write_text(json.dumps(record,indent=2)+'\n')
print('OLD_AUDIT_PASSED',len(modules),'modules;',len(pins),'provider files unchanged')

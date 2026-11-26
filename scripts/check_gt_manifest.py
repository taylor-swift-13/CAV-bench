#!/usr/bin/env python3
"""Check the frozen QCP 2.1.0 reference and original input source hashes."""
from pathlib import Path
import hashlib,json,sys
ROOT=Path(__file__).resolve().parents[1]
manifest=json.loads((ROOT/'doc/verification/qcp210/manifest.json').read_text())
expected={x['name'] for x in manifest['cases']}
actual={d.name for d in (ROOT/'ground_truth').iterdir() if d.is_dir() and (d/(d.name+'.c')).is_file()}
errors=[];checked=0
if actual!=expected:errors.append('Task set differs: missing='+str(sorted(expected-actual))+' extra='+str(sorted(actual-expected)))
for case in manifest['cases']:
 for name,h in case['sha256'].items():
  p=ROOT/name;checked+=1
  if not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest()!=h:errors.append(name)
for name,h in manifest.get('public_input_sha256',{}).items():
 p=ROOT/name;checked+=1
 if not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest()!=h:errors.append(name)
if errors:
 print('Reference integrity FAILED:');print('\n'.join(errors));sys.exit(1)
print(f'PASS: {len(actual)} tasks, {checked} reference/input/support files; QCP {manifest["qcp_tag"]} ({manifest["qcp_commit"]}).')

"""Compare every distributable file to a deterministic SHA-256 manifest.
Run --refresh only after authorized changes; this is integrity, not authenticity.
"""
import argparse,csv,hashlib,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
MANIFEST=Path('research/catalog/content_sha256.tsv')
IGNORED_DIRS={'.git','__pycache__','.venv','venv'}
IGNORED_NAMES={'score2_check','score2_check.exe'}
def inventory():
    rows={}
    for p in ROOT.rglob('*'):
        rel=p.relative_to(ROOT)
        if any(part in IGNORED_DIRS for part in rel.parts):continue
        if p.is_symlink():raise ValueError(f'symlink not allowed: {rel}')
        if not p.is_file() or rel==MANIFEST or p.name in IGNORED_NAMES or p.suffix in {'.pyc','.pyo'}:continue
        b=p.read_bytes(); rows[rel.as_posix()]=(hashlib.sha256(b).hexdigest(),len(b))
    return dict(sorted(rows.items()))
def main():
    ap=argparse.ArgumentParser(description=__doc__); ap.add_argument('--refresh',action='store_true',help='replace manifest after reviewed changes');args=ap.parse_args()
    actual=inventory()
    if args.refresh:
        with (ROOT/MANIFEST).open('w',encoding='utf-8',newline='') as f:
            w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['path','sha256','bytes']);w.writerows((p,h,n) for p,(h,n) in actual.items())
        print(f'Manifest written: {len(actual)} files');return 0
    with (ROOT/MANIFEST).open(encoding='utf-8',newline='') as f:
        records=list(csv.DictReader(f,delimiter='\t'))
    expected={r['path']:(r['sha256'],int(r['bytes'])) for r in records}
    if len(expected)!=len(records):raise ValueError('duplicate manifest paths')
    missing=sorted(expected.keys()-actual.keys());extra=sorted(actual.keys()-expected.keys());changed=sorted(k for k in expected.keys()&actual.keys() if expected[k]!=actual[k])
    if missing or extra or changed:
        print(f'Integrity check failed: missing={missing}; unexpected={extra}; changed={changed}',file=sys.stderr);return 1
    print(f'Integrity OK: {len(actual)} files; manifest itself excluded');return 0
if __name__=='__main__':raise SystemExit(main())

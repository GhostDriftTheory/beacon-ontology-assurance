"""Local diagnostic CLI. Exit nonzero on rejection; never issues PASS."""
import argparse
import hashlib
import json
from pathlib import Path
from ast_checker import check, Rejected, MAX_CHARS
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from owl_fragment import parse

def unique_pairs(pairs):
    obj={}
    for k,v in pairs:
        if k in obj: raise Rejected('duplicate JSON key')
        obj[k]=v
    return obj

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('--ast',type=Path,help='optional proposed AST as JSON; otherwise use reference parser')
    args=p.parse_args()
    try:
        if args.source.stat().st_size > MAX_CHARS*4: raise Rejected('source size limit')
        raw=args.source.read_bytes(); source=raw.decode('utf-8','strict')
        if len(source)>MAX_CHARS: raise Rejected('source size limit')
        if args.ast is not None:
            if args.ast.stat().st_size > MAX_CHARS*4: raise Rejected('AST size limit')
            ast=json.loads(args.ast.read_bytes().decode('utf-8','strict'),object_pairs_hook=unique_pairs)
        else: ast=parse(source)
        cert=check(source,ast)
        print(json.dumps({'status':'PYTHON_CHECK_ONLY', 'source_sha256':hashlib.sha256(raw).hexdigest(),
                          'names':cert.names,'statements':cert.statements,'gaps':cert.gaps,
                          'compiled_ast_mirror':cert.compiled()},ensure_ascii=True,indent=2))
        return 0
    except (ValueError, OSError, RecursionError) as e:
        print(json.dumps({'status':'REJECTED','reason':str(e)},ensure_ascii=True))
        return 1

if __name__=='__main__': raise SystemExit(main())

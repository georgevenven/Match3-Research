"""Build the notes. Use Python 3 and typst==0.15.2 with the Lato font installed."""
from pathlib import Path
import sys, typst, re
BASE=Path(__file__).resolve().parent
def build(p):
    try:
        data,warnings=typst.compile_with_warnings(str(p),root=str(BASE),format="pdf")
    except typst.TypstError as e:
        print(getattr(e,'diagnostic',e))
        raise SystemExit(1)
    if warnings:
        print('\n'.join(str(getattr(w,'diagnostic',w)) for w in warnings[:10]))
    p.with_suffix('.pdf').write_bytes(data)
    print(p.name,len(data),'bytes')
    if '--inspect' in sys.argv:
        import pymupdf as fitz
        doc=fitz.open(stream=data,filetype="pdf")
        for i,page in enumerate(doc):
            blocks=[b for b in page.get_text('blocks') if 53<b[1]<754]
            end=max((b[3] for b in blocks),default=0)
            text=" ".join(b[4] for b in blocks).replace('\n',' ')
            print(f'{i+1:>2}  {int(end):>4}  {len(text):>4}  {text[:68]}')
if __name__=='__main__':
    paths=[BASE/p for p in sys.argv[1:] if not p.startswith('-')] or [p for p in sorted(BASE.glob('*.typ')) if p.name!='style.typ']
    for p in paths:
        build(p)

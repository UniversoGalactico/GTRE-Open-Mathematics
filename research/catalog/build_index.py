"""Validate the machine-readable catalog and generate human indexes."""
from pathlib import Path
from collections import Counter
import json,re,os
from pathlib import PurePosixPath
ROOT=Path(__file__).resolve().parents[2]
CAT=ROOT/'research/catalog'
STATES={'FORMALLY_VERIFIED','INDEPENDENTLY_REVIEWED','PROOF_PENDING_REVIEW','COMPUTER_ASSISTED','FINITE_EVIDENCE','REFUTED','OPEN','INCONCLUSIVE'}
FIELDS={'id','title','state','kind','path','sources','dependencies','reproduce'}
TOPICS={
 'Counting and algebra / Conteo y álgebra': ['0026','0027','0028','0029','0047','0048','0049','0050','0051'],
 'Divisibility and modular methods / Divisibilidad y métodos modulares': ['0001','0005','0013','0017','0018','0019','0039'],
 'Rooted extensions and range / Extensiones enraizadas y rango': ['0002','0006','0007','0015','0035','0040'],
 'Topology and capacity / Topología y capacidad': ['0003','0009','0036','0037','0053','0056','0058'],
 'Inductive composition / Composición inductiva': ['0010','0014','0021','0023','0024','0031','0034','0044','0045','0055'],
 'Repair and obstructions / Reparación y barreras': ['0004','0011','0030','0032','0033','0038','0046','0052','0054'],
 'Finite evidence / Evidencia finita': ['0008','0012','0016','0020','0022','0025','0042','0043','0057','0059'],
 'Open questions / Problemas abiertos': ['0000','0041']}
def validate(rows):
    ids={r['id'] for r in rows}
    if len(ids)!=len(rows):raise ValueError('duplicate ID')
    paths=set()
    for r in rows:
        if set(r)!=FIELDS or not re.fullmatch(r'OM-\d{4}',r['id']) or r['state'] not in STATES:raise ValueError('invalid fields, state or ID')
        if any(not isinstance(r[k],str) or not r[k] for k in ('title','kind','path')):raise ValueError('invalid metadata')
        if not isinstance(r['sources'],list) or not r['sources'] or not all(isinstance(s,str) and s for s in r['sources']):raise ValueError('invalid sources')
        if not isinstance(r['dependencies'],list) or not set(r['dependencies'])<=ids:raise ValueError('unknown dependency')
        if len(set(r['dependencies']))!=len(r['dependencies']):raise ValueError('duplicate dependency')
        if r['reproduce'] is not None and not isinstance(r['reproduce'],str):raise ValueError('invalid command')
        p=(ROOT/r['path']).resolve()
        if ROOT not in p.parents or not p.is_file() or p in paths:raise ValueError('invalid or duplicate path')
        paths.add(p)
        if r['id'] not in p.read_text(encoding='utf-8'):raise ValueError('ID missing from exposition')
    edges={r['id']:r['dependencies'] for r in rows};active=set();done=set()
    def visit(k):
        if k in active:raise ValueError('dependency cycle')
        if k in done:return
        active.add(k)
        for j in edges[k]:visit(j)
        active.remove(k);done.add(k)
    for k in ids:visit(k)
    assigned=['OM-'+x for vals in TOPICS.values() for x in vals]
    if set(assigned)!=ids or len(assigned)!=len(ids):raise ValueError('topic coverage mismatch')
    return Counter(r['state'] for r in rows)
def main():
    rows=json.loads((CAT/'results.json').read_text(encoding='utf-8'));counts=validate(rows); lookup={r['id']:r for r in rows}
    def link(r):return f"[{r['id']}]({PurePosixPath(*Path(os.path.relpath(ROOT/r['path'],CAT)).parts).as_posix()})"
    lines=['# Complete result index / Índice completo','', '[Índice en español](INDEX.es.md). Choose a topic in [the research guide](../README.md) before exploring the complete catalog.','', 'Scientific states: [definitions](../../SCIENTIFIC_STATUS.md).','', '| ID | Topic / type | Scientific state | Dependencies |','|---|---|---|---|']
    for r in rows:lines.append(f"| {link(r)} | {r['title']} ({r['kind']}) | `{r['state']}` | {', '.join(r['dependencies']) or '—'} |")
    lines+=['','## Counts by state','']+[f'- {s}: {counts[s]}' for s in sorted(STATES)]+['','## Topic index','']
    for topic, vals in TOPICS.items():lines += [f'- **{topic}**: '+', '.join(link(lookup['OM-'+x]) for x in vals)+'.']
    lines+=['','Original source identifiers and reproduction commands: [results.json](results.json). IDs are stable; state changes require documented review.']
    (CAT/'INDEX.md').write_text('\n'.join(lines)+'\n',encoding='utf-8',newline='\n')
    spanish=json.loads((CAT/'summaries.es.json').read_text(encoding='utf-8'))
    if set(spanish)!=set(lookup) or any(set(d)!={'title','scope'} or not all(isinstance(v,str) and v for v in d.values()) for d in spanish.values()):
        raise ValueError('Spanish summary coverage or fields mismatch')
    names={'FORMALLY_VERIFIED':'Formalmente verificado','INDEPENDENTLY_REVIEWED':'Revisión independiente','PROOF_PENDING_REVIEW':'Argumento pendiente','COMPUTER_ASSISTED':'Prueba asistida por computadora','FINITE_EVIDENCE':'Evidencia finita','REFUTED':'Afirmación refutada','OPEN':'Abierto','INCONCLUSIVE':'Inconcluso'}
    es=['# Índice completo en español','', '[Inicio](../../README.es.md) · [Guía por temas](../README.es.md) · [English index](INDEX.md)','', 'Las fichas siguientes traducen el tema y el límite principal. Los contratos matemáticos y comandos exactos están en cada exposición y en [results.json](results.json). Los argumentos pendientes no están certificados.','', '## Estados científicos','']
    es += [f'- {names[state]}: {counts[state]}' for state in sorted(STATES) if counts[state]]
    for topic,vals in TOPICS.items():
        es += ['', '## '+topic.split(' / ')[1],'','| Resultado | Estado | Alcance o límite |','|---|---|---|']
        for x in vals:
            r=lookup['OM-'+x];d=spanish[r['id']]
            es.append(f"| {link(r)} — {d['title']} | {names[r['state']]} | {d['scope']} |")
    es+=['','[Definición exacta de estados](../../SCIENTIFIC_STATUS.md) · [Esquema de datos](result_schema.json).']
    (CAT/'INDEX.es.md').write_text('\n'.join(es)+'\n',encoding='utf-8',newline='\n');print(dict(counts))
if __name__=='__main__':main()

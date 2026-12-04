"""Check dated English READMEs and their repository-contained file links."""
from pathlib import Path
from urllib.parse import unquote, urlsplit
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[2]
READMES = ['README.md', 'lean/README.md']
records = []
for relative in READMES:
    path = ROOT/relative
    content = path.read_text(encoding='utf-8')
    issues = []
    banned = re.findall(r'paper[\s_-]*b(?![A-Za-z])', content, flags=re.I)
    if banned:
        issues.append('Forbidden obsolete project label')
    if re.search(r'[\u4e00-\u9fff]', content):
        issues.append('README is not entirely English')
    if '2026-12-04' not in content:
        issues.append('Missing required date')
    links = re.findall(r'(?<!!)\[[^\]]+\]\(([^)]+)\)', content)
    internal = []
    external = []
    for link in links:
        link = link.strip().removeprefix('<').removesuffix('>')
        parsed = urlsplit(link)
        if parsed.scheme in {'http','https'}:
            external.append(link)
            continue
        if parsed.scheme:
            issues.append(f'Unsupported link scheme: {link}')
            continue
        if not parsed.path:
            continue
        target = (path.parent/unquote(parsed.path)).resolve()
        if not target.is_relative_to(ROOT.resolve()):
            issues.append(f'File link leaves the repository: {link}')
        elif not target.exists():
            issues.append(f'Missing included file: {link}')
        internal.append(link)
    records.append({'file':relative,'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
                    'links':len(links),'internal_links':internal,'external_links':external,
                    'forbidden_label_matches':len(banned),'issues':issues,
                    'passed':not issues})
result = {'checked_date':'2026-12-04','status':'passed' if all(x['passed'] for x in records) else 'failed',
          'files':records,'link_count':sum(x['links'] for x in records),
          'internal_link_count':sum(len(x['internal_links']) for x in records),
          'scope':'README text, date and local link containment; does not certify mathematical completion.'}
out = ROOT/'lean/audit/readme_review.json'
out.write_text(json.dumps(result,indent=2),encoding='utf-8')
print(json.dumps({k:v for k,v in result.items() if k!='files'},indent=2))
raise SystemExit(0 if result['status']=='passed' else 1)

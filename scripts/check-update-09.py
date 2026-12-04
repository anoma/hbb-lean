from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
output = root / 'docs/verification-source-update-09.json'

def strip_lean(text):
    out = []
    i = 0
    depth = 0
    quoted = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                if text[i] == '\n':
                    out.append('\n')
                i += 1
        elif quoted:
            if text[i] == '\\':
                i += 2
            elif text[i] == '"':
                quoted = False
                out.append(' ')
                i += 1
            else:
                if text[i] == '\n':
                    out.append('\n')
                i += 1
        elif text.startswith('/-', i):
            depth = 1
            out.append(' ')
            i += 2
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            quoted = True
            out.append(' ')
            i += 1
        else:
            out.append(text[i])
            i += 1
    if depth or quoted:
        raise ValueError('Unclosed comment or string')
    return ''.join(out)

lean = sorted(p for p in root.rglob('*.lean') if '.lake' not in p.parts and '.git' not in p.parts)
holes = []
for p in lean:
    content = strip_lean(p.read_text())
    for match in re.finditer(r'\b(?:sorry|admit|axiom)\b', content):
        holes.append({'path': str(p.relative_to(root)), 'line': 1 + content.count('\n', 0, match.start()), 'token': match.group()})

docs = [root / 'README.md', *sorted((root / 'docs').glob('*.md')),
        root / 'docs/superpowers/plans/2026-12-03-exposure-optimum.md']
links = 0
broken = []
controls = []
for p in docs:
    content = p.read_text()
    for i, c in enumerate(content):
        if ord(c) < 32 and c not in '\n\t\r':
            controls.append({'path': str(p.relative_to(root)), 'offset': i, 'code': ord(c)})
    content = re.sub(r'```[^\n]*\n.*?```', '', content, flags=re.S)
    content = re.sub(r'`+[^`]*`+', '', content)
    for match in re.finditer(r'\[[^\]\n]*\]\(([^)\n]+)\)', content):
        target = match.group(1).split('#', 1)[0]
        if not target or re.match(r'^[a-zA-Z][a-zA-Z0-9+.-]*:', target):
            continue
        links += 1
        if not (p.parent / target).is_file() and (p.parent / target).resolve() != output:
            broken.append({'document': str(p.relative_to(root)), 'target': target})

result = {
    'lean_files_scanned': len(lean),
    'proof_holes_or_declared_axioms': holes,
    'documents_checked': len(docs),
    'relative_file_links_checked': links,
    'broken_file_links': broken,
    'invalid_control_characters': controls,
}
output.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
if holes or broken or controls:
    raise SystemExit(1)

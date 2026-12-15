import re

DECL = {'theorem','lemma','def','abbrev','instance','structure','class','inductive','opaque','example','axiom'}
MODS = {'private','protected','noncomputable','unsafe','partial','nonrec','local','scoped'}
CMDS = DECL | MODS | {'import','namespace','section','end','open','variable','universe','attribute',
        'set_option','mutual','omit','include','notation','infix','infixl','infixr','prefix','postfix','macro',
        'syntax','elab','macro_rules','declare_syntax_cat','initialize','deriving','export','alias',
        'run_cmd','instance','irreducible_def','add_decl_doc','library_note','open_locale','recall','syntax_rules'}

def line_states(lines):
    """For each line return (depth_at_start). Tracks nested block comments, ignores strings (best-effort)."""
    depth = 0
    out = []
    for ln in lines:
        out.append(depth)
        i = 0
        n = len(ln)
        while i < n:
            if depth == 0 and ln.startswith('--', i):
                break
            if ln.startswith('/-', i):
                depth += 1; i += 2; continue
            if depth > 0 and ln.startswith('-/', i):
                depth -= 1; i += 2; continue
            if depth == 0 and ln[i] == '"':
                # skip string literal
                i += 1
                while i < n and ln[i] != '"':
                    if ln[i] == '\\': i += 1
                    i += 1
            i += 1
    return out

def first_word(ln):
    m = re.match(r'(@\[|/--|/-!|/-|#?[A-Za-z_][A-Za-z_0-9.]*)', ln)
    return m.group(1) if m else None

def kind_of(text):
    """Determine chunk kind: ('decl', kw) / ('cmd', kw) / ('prefix',) / ('doc',) """
    s = text
    while True:
        s = s.lstrip()
        if s.startswith('/--') or s.startswith('/-!') or s.startswith('/-'):
            # skip comment (nested)
            d = 0; i = 0
            while i < len(s):
                if s.startswith('/-', i): d += 1; i += 2; continue
                if s.startswith('-/', i):
                    d -= 1; i += 2
                    if d == 0: break
                    continue
                i += 1
            isdoc = s.startswith('/--')
            isplain = not isdoc
            s = s[i:]
            if not s.strip():
                return ('prefix',) if isdoc else ('doc',)
            continue
        if s.startswith('--'):
            s = s[s.find('\n')+1:] if '\n' in s else ''
            if not s.strip(): return ('doc',)
            continue
        if s.startswith('@['):
            d = 0; i = 0
            while i < len(s):
                if s[i] == '[': d += 1
                elif s[i] == ']':
                    d -= 1
                    if d == 0: i += 1; break
                i += 1
            s = s[i:]
            if not s.strip(): return ('prefix',)
            continue
        m = re.match(r'[A-Za-z_#][A-Za-z_0-9.]*', s)
        if not m: return ('cmd', '?')
        w = m.group(0)
        if w in MODS:
            s = s[len(w):]
            if not s.strip(): return ('prefix',)
            continue
        if w == 'class':
            return ('decl', 'class')
        if w in DECL: return ('decl', w)
        if w == 'mutual': return ('mutual',)
        return ('cmd', w)

def chunks(text):
    """Split file text into chunks: list of dict(start,end (1-based inclusive lines), text, kind)."""
    lines = text.split('\n')
    st = line_states(lines)
    starts = []
    for i, ln in enumerate(lines):
        if st[i] != 0 or not ln or ln[0] in ' \t': continue
        w = first_word(ln)
        if w is None: continue
        if w in ('/-', '/--', '/-!', '@[') or w in CMDS or w.startswith('#'):
            starts.append(i)
    if not starts: return [dict(start=1, end=len(lines), text=text, kind=('cmd','?'))]
    # preamble before first start
    bounds = [0] + starts if starts[0] != 0 else starts
    res = []
    for k, b in enumerate(bounds):
        e = bounds[k+1] if k+1 < len(bounds) else len(lines)
        res.append(dict(start=b+1, end=e, text='\n'.join(lines[b:e]) + ('\n' if e < len(lines) else ''), kind=None))
    # compute kinds; merge prefix chunks into following chunk
    merged = []
    pending = None
    for c in res:
        c['kind'] = kind_of(c['text'])
        if pending is not None:
            c = dict(start=pending['start'], end=c['end'], text=pending['text'] + c['text'], kind=None)
            c['kind'] = kind_of(c['text'])
            pending = None
        if c['kind'] == ('prefix',):
            pending = c; continue
        merged.append(c)
    if pending: merged.append(pending)
    # handle mutual blocks: merge from 'mutual' until matching 'end' chunk
    out = []
    i = 0
    while i < len(merged):
        c = merged[i]
        if c['kind'] == ('mutual',):
            j = i + 1
            depth = 1
            while j < len(merged):
                if merged[j]['kind'] == ('cmd', 'end'):
                    break
                j += 1
            cc = dict(start=c['start'], end=merged[j]['end'], text=''.join(m['text'] for m in merged[i:j+1]), kind=('decl', 'mutual'))
            out.append(cc); i = j + 1; continue
        out.append(c); i += 1
    # merge `... in` prefix commands with the following chunk
    def ends_in(t):
        ls=[l for l in t.split('\n') if l.strip() and not l.strip().startswith('--')]
        return bool(ls) and re.search(r'(^|\s)in\s*$', ls[-1]) is not None
    res2=[]
    i=0
    while i<len(out):
        c=out[i]
        grp=[c]
        while c['kind'][0]=='cmd' and c['kind'][1] not in ('end',) and ends_in(c['text']) and i+1<len(out):
            i+=1; c=out[i]; grp.append(c)
        if len(grp)>1:
            c=dict(start=grp[0]['start'],end=grp[-1]['end'],text=''.join(g['text'] for g in grp),kind=grp[-1]['kind'])
        res2.append(c); i+=1
    return res2

def _groups(s):
    """split binder string into top-level bracket groups; return None if not parseable."""
    pairs={'(':')','{':'}','[':']','⦃':'⦄'}
    out=[]; i=0; n=len(s)
    while i<n:
        ch=s[i]
        if ch.isspace(): i+=1; continue
        if ch not in pairs: return None
        close=pairs[ch]; d=0; j=i
        stack=[]
        while j<n:
            c=s[j]
            if c in pairs: stack.append(pairs[c])
            elif stack and c==stack[-1]:
                stack.pop()
                if not stack: break
            j+=1
        if j>=n: return None
        out.append(s[i:j+1]); i=j+1
    return out

def explode(c):
    """split variable/include/omit/open commands into one command per binder/name; sets 'key'."""
    c['key']=str(c['start'])
    if c['kind'][0]!='cmd': return [c]
    kw=c['kind'][1]
    t=c['text']
    # strip trailing comments is hard; only handle comment-free chunks
    body=t.rstrip('\n')
    if '--' in body or '/-' in body: return [c]
    m=re.match(r'^(variable|include|omit|open)\b(.*)$',body,re.S)
    if not m or kw!=m.group(1): return [c]
    rest=m.group(2).strip()
    if kw=='variable':
        g=_groups(rest)
        if not g or len(g)<2: return [c]
        parts=['variable '+x for x in g]
    elif kw=='include':
        ns=rest.split()
        if len(ns)<2: return [c]
        parts=['include '+x for x in ns]
    elif kw=='open':
        if any(ch in rest for ch in '()') or ' hiding' in rest or 'renaming' in rest or ' in' in rest or 'scoped' in rest: return [c]
        ns=rest.split()
        if len(ns)<2: return [c]
        parts=['open '+x for x in ns]
    elif kw=='omit':
        if rest.endswith(' in'): return [c]
        g=_groups(rest)
        if not g or len(g)<2: return [c]
        parts=['omit '+x for x in g]
    out=[]
    for k,p in enumerate(parts):
        d=dict(start=c['start'],end=c['end'],text=p+'\n',kind=c['kind'],key=f"{c['start']}.{k}",orig=t,n=len(parts))
        out.append(d)
    # preserve trailing blank lines
    tail=t[len(body):]
    if len(tail)>1: out[-1]['text']+=tail[1:]
    return out

_chunks_orig=chunks
def chunks(text):
    res=[]
    for c in _chunks_orig(text): res+=explode(c)
    return res

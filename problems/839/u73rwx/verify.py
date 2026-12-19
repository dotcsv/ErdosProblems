"""A finite local test about four windows of unforced holes."""
from itertools import combinations
from subprocess import run
from sys import argv
def check(ok,detail):
    if not ok:
        raise ValueError(detail)
def model(weighted,short):
    gap, sep, margin = 10, 6, 4
    if short:
        w, bound, lengths = 36, (16 if weighted else 9), (2,3,4)
    else:
        w, bound, lengths = 32, (22 if weighted else 13), (2,3,4,6,8)
    layers = (2,6,8,24)
    # (r,s) = r times u plus s, for even u >= 8.
    rows=(1,2,3,4,6,8,12,24)
    J={r:range(-margin, w*r//2+margin+1) for r in rows}
    names={}
    clauses=[]
    def var(*key):
        return names.setdefault(key,len(names)+1)
    def add(*lits):
        clauses.append(lits)
    def A(r,s):return var("A",r,s)
    def F(r,s):return var("F",r,s)
    def H(r,s):return var("H",r,s)
    for r in rows:
        for s in J[r]:
            add(-A(r,s),-F(r,s))
            if r in layers:
                add(A(r,s),F(r,s),H(r,s))
            for k in lengths:
                if r*k not in rows:continue
                for more in combinations(range(1,gap+1),k-1):
                    y=k*s+sum(more)
                    if y not in J[r*k]:continue
                    add(*[-A(r,s+j) if not j or j in more else A(r,s+j)
                          for j in range(more[-1]+1)],F(r*k,y) if k==2 else -A(r*k,y))
            if r%2:continue
            pairs={}
            for g in range(1,sep):
                if (s+g)%2:continue
                p=var("pair",r,s,g);pairs[g]=p
                left=(s-g)//2
                add(-p,A(r//2,left))
                add(-p,A(r//2,left+g))
                for j in range(1,g):add(-p,-A(r//2,left+j))
            for d in range(1,sep+1):
                for y in (s+d,s-d):
                    if y in J[r]:
                        add(-F(r,s),-F(r,y),*(p for g,p in pairs.items() if g<d))
    hits=[]
    for j in range(w):
        for r in layers:
            m=r//2
            mark=var("mark",j,r)
            hits.extend([mark]*(2 if weighted and r in (2,8) else 1))
            for s in range(m*j,m*(j+1)):
                add(-H(r,s),mark)
    prev={}
    for j,h in enumerate(hits):
        now={k:var("prefix",j,k) for k in range(1,min(j+1,bound)+1)}
        add(-h,now[1])
        for k,p in prev.items():
            add(-p,now[k])
            if k<bound:add(-h,-p,now[k+1])
        prev=now
    add(-prev[bound])
    return len(names),clauses
def lrat(variables, clauses, lines):
    # We retain all verified clauses, even if the solver suggests deletion.
    known = {i: c for i, c in enumerate(clauses, 1)}
    steps = 0
    for line in lines:
        parts = line.split()
        if len(parts) < 2 or parts[1] == 'd' or parts[0] in ('s', 'c'):
            continue
        index, *values = map(int, parts)
        check(index > 0 and index not in known, 'duplicate clause id')
        split = values.index(0)
        candidate = tuple(values[:split])
        check(all(0 < abs(x) <= variables for x in candidate), 'improper literal')
        check(values[-1] == 0 and split < len(values)-1, 'missing LRAT terminator')
        # Falsify the candidate, then propagate using only available clauses.
        false = set(candidate)
        conflict = any(-x in false for x in candidate)
        for hint in values[split+1:-1]:
            if conflict:
                break
            check(hint in known, ('unknown antecedent', hint))
            remaining = {x for x in known[hint] if x not in false}
            if not remaining:
                conflict = True
                break
            check(len(remaining) == 1, ('non-unit antecedent', index, hint))
            false.add(-remaining.pop())
        check(conflict, ('missing conflict', index))
        known[index] = candidate
        steps += 1
        if not candidate:
            return steps
    raise ValueError('no verified empty clause')


def verify(executable,weighted,short):
    variables, clauses = model(weighted,short)
    dimacs = 'p cnf %d %d\n' % (variables, len(clauses))
    dimacs += ''.join(' '.join(map(str, c))+' 0\n' for c in clauses)
    result = run([executable, '-q', '--plain', '--lrat', '--no-binary', '-', '-'],
                 input=dimacs, text=True, capture_output=True)
    check(result.returncode == 20, result.returncode)
    steps = lrat(variables, clauses, result.stdout.splitlines())
    print('%d variables, %d clauses, %d verified steps through contradiction.'
          % (variables, len(clauses), steps), flush=True)



if __name__ == "__main__":
    for short in (False,True):
        for weighted in (False,True):
            verify(argv[1],weighted,short)

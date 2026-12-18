"""A second check using tuples, syndrome tables and logarithms of scales."""
from decimal import Decimal, localcontext
from itertools import product
from math import ceil
from hashlib import sha256


def check(test):
    if not test:
        raise ValueError("inconsistent rule")


def logs(j, degree=4):
    # q=2^j. D=8 sqrt(mn)+O(1), floors and the final +1 bounded below.
    with localcontext() as ctx:
        ctx.prec=45
        ln2=Decimal(2).ln()
        t=j*ln2
        u=Decimal(ceil(t))
        n=10*t+14*u.ln()
        k=n-6*ln2-2*t
        d=k-(100*u).ln()
        m=2*t+degree*u.ln()
        side=3*ln2+(m+n)/2
        # Here exp(k), exp(d), exp(side) are enormous. Allow a factor
        # of two for integer effects and use d_actual >= .99 exp(d).
        check(min(k,d,side)>100)
        exponent=Decimal("0.99")*(m+d-n-2*ln2).exp()/t
        check(m+ln2 < exponent)
        check((1+n-d).ln()+d+ln2 < k-Decimal(10).ln())
        check(m+m.ln() < side-10)
        check(m+side+Decimal(2000).ln()<n-2*t)
        check(max(m+side+5*ln2,k+ln2)+ln2+(8*ln2).ln()<n-2*t)
        check(2*side>n+6*ln2 and 4*ln2>2)
        # Read off the affine law for log(mD) in t, log u, and invert.
        f=lambda x,y: (6*x+3*degree*y+10*x+14*y)//2
        check(f(1,0)==8 and f(0,1)==13 and 14-f(0,1)==1)
        check(4*64*100==25600 and degree-1-1==2)


def bits(k):
    return list(product((0,1),repeat=k))


def pack(x):
    return sum(v*2**i for i,v in enumerate(reversed(x)))


def plus(*words):
    return tuple(sum(col)%2 for col in zip(*words))


def table(rows):
    return {s:tuple(sum(a*b for a,b in zip(s,col))%2 for col in zip(*rows))
            for s in bits(len(rows))}


def code():
    # At d=1 the condition on A is equivalent to distinct nonzero
    # columns. With seven columns and k=3 they exhaust all seven labels.
    # Sorting these columns minimises the concatenation of the rows.
    rows=tuple(zip(*bits(3)[1:]))
    for last in bits(7):
        full=rows+(last,)
        words=table(full)
        if all(sum(w)>=2 for a,w in words.items() if any(a)):
            return full


def syndrome(rows,mask):
    return tuple(sum(a*b for a,b in zip(row,mask))%2 for row in rows)


def column_rule(rows,s,c,r,j):
    # Swap the registers bit by bit. Add each selected row separately.
    cols=[list(row) for row in c]
    for i in range(len(c[0])):
        cols[j-1][i],cols[j][i]=c[j][i],c[j-1][i]
    rec=list(r)
    for selected,row in zip(s,rows):
        if selected:
            rec[j-1]=plus(rec[j-1],row)
    return tuple(map(tuple,cols)),tuple(rec)


def recover(estimated,final,leader):
    seq=[(0,)*len(final)]+list(estimated)+[final]
    return plus(*(leader[plus(a,b)] for a,b in zip(seq,seq[1:])))


def majority(relative,flags):
    z=tuple(int(a!=relative[0]) for a in relative)
    if sum(f*(2*i-1) for f,i in zip(flags,z))>0:
        return tuple(1-i for i in z)
    return z


def marker():
    # Square of side three, one occupied position, q=1.
    offsets=list(product(range(-2,3),repeat=2))
    sites=list(product(range(3),repeat=2))[1:]
    samples=[]
    for dx,dy in offsets+[(4,4)]:
        mask={(x,y):(x-dx,y-dy) for x,y in sites if (x,y)!=(dx,dy)}
        samples.append(((dx,dy),mask))
    def passes(b):
        for delta,mask in samples:
            if delta==(0,0):
                continue
            same=sum(b[i]==b.get(j,1) for i,j in mask.items())
            if 8*same>5*len(mask):
                return False
        return True
    rows=list(product((1,-1),repeat=8))
    word=next(row for row in rows if passes(dict(zip(sites,row))))
    b=dict(zip(sites,word))
    def accept(y):
        return all(4*sum(b[i]!=y[i] for i in mask)<=len(mask)
                   for delta,mask in samples)
    check(accept(b) and not accept(dict.fromkeys(sites,-1)))
    decisions=bytes(accept(dict(zip(sites,y))) for y in rows)
    return word,sum(decisions),decisions


def run():
    # Track decay exponents in eighths of a power.
    original=9*8
    branching=original//2-8
    check(branching==28 and branching//4==7 and branching//2==14)
    # delta = h^4, v = h+2h(1+h).
    h=Decimal("0.25")
    check(8*(h+2*h*(1+h))==24*h+16*h*h and 2*(h*h).sqrt()<=Decimal("0.5"))
    check(2*6>4+6 and 4+6==10)
    check(8**2==32*2 and 2*(2+1)-8==-2)
    check(2*(2+3)-16==-6 and 3-2==1)  # epsilon=1/8 in sixteenths
    digest=sha256()
    B=code()
    A=B[:-1]
    labels=table(A)
    allwords=set(table(B).values())
    check(len(allwords)==16)
    errors=sorted(bits(7),key=lambda x:(sum(x),x))
    leader={}
    for e in errors:
        leader.setdefault(syndrome(A,e),e)
    check(set(leader.values())==set(errors[:8]))
    for s,v in labels.items():
        for x in bits(7):
            c=(x,tuple(1-i for i in x),errors[0])
            r=c[:2]
            for j in (1,2):
                new,rec=column_rule(A,s,c,r,j)
                check(tuple(map(tuple,new))==c[:j-1]+(c[j],c[j-1])+c[j+1:])
                digest.update(bytes(map(pack,new+rec)))
                check(rec[j-1]==plus(r[j-1],v))
                check(column_rule(A,s,new,rec,j)==(c,r))
    total=0
    for x in bits(7):
        bit=next(e for e in errors if plus(x,e) in allwords)
        check(plus(bit,x) in allwords)
        nearest=min(labels,key=lambda s:(sum(plus(x,labels[s])),plus(x,labels[s])))
        for last in bits(3):
            correction=recover([nearest],last,leader)
            check(syndrome(A,correction)==last)
            total+=pack(correction)
            digest.update(bytes((pack(bit),pack(correction),1)))
        digest.update(bytes((x.count(1)>x.count(0),)))
    for a,b,c in product(errors[:8],repeat=3):
        phases=(a,plus(a,b),plus(a,b,c))
        s=[syndrome(A,t) for t in phases]
        check(recover(s[:-1],s[-1],leader)==phases[-1])
    for flags,phase in product(bits(4),repeat=2):
        choice=majority(phase,flags)
        digest.update(bytes((pack(choice),)))
        check(choice==min([phase,tuple(1-i for i in phase)],
                          key=lambda z:(sum(f*i for f,i in zip(flags,z)),z)))
    for j in [100000,160000]:
        logs(j)
    try:
        logs(100000,3)
    except ValueError:
        print("REJECT short schedule")
    else:
        raise RuntimeError("missed mutation")
    word,accepted,decisions=marker()
    digest.update(decisions)
    print("PASS",tuple(map(pack,B)),total,word,accepted)
    print(digest.hexdigest())


if __name__=="__main__":
    run()

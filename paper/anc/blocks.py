"""Integer version of the recording rule. No large K or factorial is allocated."""
from fractions import Fraction
from itertools import product
from math import ceil, exp, isqrt, log
from hashlib import sha256


def require(x):
    if not x:
        raise ValueError("rule failed")


def parameters(q, power=4):
    u = ceil(log(q))
    n, m = q**10*u**14, q*q*u**power
    k = n//(64*q*q)
    d = k//(100*u)
    D = 8*(1+isqrt(m*n-1))+1
    return u, n, k, d, m, D, 4*m*D  # last = log_2 K


def scales(q, power=4):
    u,n,k,d,m,D,L = parameters(q,power)
    T = log(q)
    spacing = log(m+1)-exp(log(m*d)-log(4*n)-log(T))
    # Log-ratios for code, recordings, flag, bit union and marker tests.
    H = n//(q*q)
    require(spacing < 0)
    require(log(2*d)+log(1+log(n)-log(2*d)) < log(k)-log(10))
    require(log(m)+log(log(m)) < log(D)-10)
    require(log(m*D) < log(H)-log(1000))
    require(log((L+k+1)*8)+log(log(2)) < log(H))
    # m! <= m^m, T>1, exp(-D)T<1. Thus -log p <= 1+m(D+2 log m).
    require(2*log(m)+1 < D//100 and 4*log(2)>2)
    require(4*m*D < H and D*D > 64*n)
    # Rational exponents of q,u for mD and n/q^2, spacing and time.
    Dpow = tuple(Fraction(a+b,2) for a,b in zip((10,14),(2,power)))
    a,b = Dpow[0]+2, Dpow[1]+power
    require((1/a,-b/a,14-b,power-2)==(Fraction(1,8),-Fraction(13,8),1,2))
    return spacing


def syn(rows,z):
    result=0
    for r in rows:
        result=2*result+((r&z).bit_count()%2)
    return result


def encode(rows,a):
    result=0
    for j,r in enumerate(reversed(rows)):
        if a>>j & 1:
            result ^= r
    return result


def matrix(n,k,d):
    def search(rows,span):
        if len(rows)==k and any(not syn(rows,z) for z in range(1,1<<n)
                                if z.bit_count()<=2*d):
            return None
        if len(rows)==k+1:
            return rows
        for r in range(1,1<<n):
            coset={c^r for c in span}
            if min(z.bit_count() for z in coset)*4>=n:
                ans=search(rows+(r,),span|coset)
                if ans is not None:
                    return ans
    return search((),{0})


def minmask(masks):
    return min(masks,key=lambda x:(x.bit_count(),x))


def step(A,syndrome,clocks,records,j):
    c=list(clocks)
    r=list(records)
    c[j-1],c[j]=c[j],c[j-1]
    r[j-1] ^= encode(A,syndrome)
    return tuple(c),tuple(r)


def read(n,B,x,clocks,records,final):
    A=B[:-1]
    bit=minmask(x^encode(B,a) for a in range(1<<len(B)))
    flag=2*clocks[-1].bit_count()>n
    prev=phase=0
    estimates=[]
    if flag:
        for word in records:
            err=minmask(word^encode(A,s) for s in range(1<<len(A)))
            estimates.append(next(s for s in range(1<<len(A)) if encode(A,s)==word^err))
    for cur in estimates+[final]:
        phase ^= minmask(t for t in range(1<<n) if syn(A,t)==cur^prev)
        prev=cur
    return bit,phase,flag


def vote(size,relative,flags):
    mask=(1<<size)-1
    return min((relative,relative^mask),key=lambda z:((z&flags).bit_count(),z))


def marks(D,payload,q):
    # Each test lists marker and shifted marker indices.
    sites=[divmod(i,D) for i in range(payload,D*D)]
    shifts=[]
    for a,b in product(range(1-D,D),repeat=2):
        pairs=[]
        for j,(x,y) in enumerate(sites):
            u,v=x-a,y-b
            if 0<=u<D and 0<=v<D:
                if (u,v) not in sites:
                    continue
                pairs.append((j,sites.index((u,v))))
            else:
                pairs.append((j,None))
        shifts.append(((a,b),pairs))
    allsites=[(j,None) for j in range(len(sites))]
    shifts.append((None,allsites))
    for b in product((1,-1),repeat=len(sites)):
        if all(4*q*sum(b[i]*(1 if j is None else b[j]) for i,j in t)<=len(t)
               for a,t in shifts if a!=(0,0)):
            return b,shifts
    raise ValueError("no marker pattern")


def predicate(b,shifts,y,q):
    return all(2*q*sum(b[i]*y[i] for i,_ in t)>=len(t) for _,t in shifts)


def tests():
    # Exponent bookkeeping: split, branching, fourth-root repair and area.
    split=Fraction(-9,2)
    err=split+1
    require((err,err/4,err/2)==(Fraction(-7,2),Fraction(-7,8),Fraction(-7,4)))
    require(8*3==24 and 8*2==16 and Fraction(1,16)*4==Fraction(1,4))
    require(4+6==10 and 12>10 and 12>2)
    require(32*Fraction(1,8)**2==Fraction(1,2))
    require(2*(Fraction(1,4)+Fraction(1,8))-1==Fraction(-1,4))
    require(2*(1+Fraction(1,2))==3)
    n,k,d=7,3,1
    digest=sha256()
    B=matrix(n,k,d)
    A=B[:-1]
    require(len({syn(A,1<<i) for i in range(n)}-{0})==n)
    for s in range(1<<k):
        for x in range(1<<n):
            c=(x,127-x,0)
            r=(x,127-x)
            for j in (1,2):
                c1,r1=step(A,s,c,r,j)
                require(step(A,s,c1,r1,j)==(c,r))
                digest.update(bytes(c1+r1))
                require(r1[j-1]^r[j-1]==encode(A,s))
                require(c1[j]==c[j-1] and c1[j-1]==c[j])
    # All error masks for one noisy record and every final syndrome.
    total=0
    for x in range(128):
        for final in range(8):
            bit,z,flag=read(n,B,x,(0,127),(x,),final)
            require(syn(A,z)==final and flag)
            require(bit==minmask(x^encode(B,s) for s in range(16)))
            digest.update(bytes((bit,z,flag)))
            total+=z
        # A clock decision tests all possible final strings.
        digest.update(bytes((read(n,B,0,(127,x),(0,),0)[2],)))
    for a,b,c in product([0]+[1<<i for i in range(n)],repeat=3):
        r=tuple(encode(A,syn(A,t)) for t in (a,a^b))
        require(read(n,B,0,(0,0,127),r,syn(A,a^b^c))[:2]==(0,a^b^c))
    for f,x in product(range(16),repeat=2):
        y=vote(4,x&7 if x<8 else x^15,f)
        digest.update(bytes((y,)))
        require(y in (x,x^15))
        if (x&f).bit_count()*2<f.bit_count():
            require(y==x)
    b,shifts=marks(3,1,1)
    decisions=bytes(predicate(b,shifts,y,1) for y in product((1,-1),repeat=len(b)))
    digest.update(decisions)
    accepted=sum(decisions)
    require(predicate(b,shifts,b,1) and not predicate(b,shifts,(-1,)*len(b),1))
    for j in [100000,160000]:
        scales(1<<j)
    try:
        scales(1<<100000,3)
    except ValueError:
        print("REJECT short schedule")
    else:
        raise RuntimeError("missed mutation")
    print("PASS",B,total,b,accepted)
    print(digest.hexdigest())


if __name__=="__main__":
    tests()

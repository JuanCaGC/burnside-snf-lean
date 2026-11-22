# Independent relation construction: does not include BurnsideC or project scripts.
# Uses Oscar/Nemo arbitrary-precision integer Smith normal form as an independent
# check of research formulas, not as a kernel proof.
using Oscar
canon(N,a,b)=min((mod(a,N),mod(b,N)),(mod(b,N),mod(a,N)),
                (mod(-a,N),mod(-b,N)),(mod(-b,N),mod(-a,N)))
signcanon(N,a,b)=min((mod(a,N),mod(b,N)),(mod(-a,N),mod(-b,N)))
function primary(ds)
    out=BigInt[]
    for d0 in ds
        d=abs(BigInt(d0)); q=BigInt(2)
        while q*q<=d
            power=BigInt(1)
            while d%q==0
                d÷=q;power*=q
            end
            power>1 && push!(out,power)
            q+=1
        end
        d>1 && push!(out,d)
    end
    sort(out)
end
function inspect(N,cone=false)
    cs=cone ? signcanon : canon
    pairs=sort!(unique([cs(N,a,b) for a in (cone ? 0 : 1):N-1 for b in (cone ? 0 : 1):N-1 if gcd(gcd(a,b),N)==1]))
    idx=Dict(p=>i for (i,p) in enumerate(pairs))
    rs=Vector{Pair{Int,Int}}[]
    for (i,(a,b)) in enumerate(pairs)
        if !cone && mod(a+b,N)==0
            push!(rs,[i=>1])
        end
        if cone || a!=b
            push!(rs,[i=>1,idx[cs(N,a-b,b)]=>-1,idx[cs(N,a,b-a)]=>-1])
        end
    end
    A=zero_matrix(ZZ,length(rs),length(pairs))
    for (i,row) in enumerate(rs), (j,v) in row
        A[i,j]+=v
    end
    D=snf(A)
    ds=[abs(BigInt(D[i,i])) for i in 1:min(nrows(D),ncols(D))]
    return length(pairs)-count(!iszero,ds),primary(filter(x->x>1,ds)),size(A)
end
for N in 4:40
    primitive=count(gcd(gcd(a,b),N)==1 for a in 0:N-1 for b in 0:N-1)
    n=primitive÷2;@assert primitive%2==0 && n%6==0
    m=n÷6;phi=count(gcd(a,N)==1 for a in 1:N-1)
    beta=isodd(N) ? phi÷2 : (N%4==0 ? phi : 3phi÷2)
    ranknum=m+2-phi÷2-beta;@assert ranknum%2==0
    free,tors,shape=inspect(N)
    expected=primary(vcat([isodd(N) ? m : 2m],fill(2,isodd(N) ? beta-1 : beta-2)))
    @assert free==ranknum÷2 && tors==expected (N,free,tors,expected)
    println("Q N=$N shape=$shape free=$free primary=$tors PASS");flush(stdout)
end
for N in 4:24
    n=count(gcd(gcd(a,b),N)==1 for a in 0:N-1 for b in 0:N-1)÷2
    free,tors,shape=inspect(N,true)
    @assert free==n÷6+1 && tors==primary([n÷6]) (N,free,tors)
    println("CONE N=$N shape=$shape free=$free primary=$tors PASS");flush(stdout)
end
println("PASS: 37 interior and 21 cone presentations; finite checks, no general proof")

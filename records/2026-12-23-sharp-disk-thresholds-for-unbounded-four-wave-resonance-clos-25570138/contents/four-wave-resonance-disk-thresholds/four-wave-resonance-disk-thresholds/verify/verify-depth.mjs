// Enclose the polarized fourth order Hamiltonian coefficient using
// integers in units of 2^-112. Every division is rounded outwards.
function finiteA(HL,HU,D=10n**18n) {
  const B=1n<<112n
  const I=x=>[BigInt(x)*B,BigInt(x)*B]
  const plus=(...A)=>A.reduce(([l,h],[a,b])=>[l+a,h+b])
  const minus=([a,b])=>[-b,-a]
  function floor(a,b) {
    if(!b)throw Error('dividing by zero')
    if(b<0n)return floor(-a,-b)
    return a/b-(a<0n&&a%b!==0n?1n:0n)
  }
  const min=(a,b)=>a<b?a:b, max=(a,b)=>a>b?a:b
  const mul=(...A)=>A.reduce(([l,h],[a,b])=>{
    const p=[l*a,l*b,h*a,h*b]
    return [floor(p.reduce(min),B),-floor(-p.reduce(max),B)]
  })
  function div(a,[l,h]){
    if(l<=0n&&h>=0n)throw Error('zero in denominator')
    return mul(a,[floor(B*B,h),-floor(-B*B,l)])
  }
  function isqrt(n){
    if(n<0n)throw Error('negative radicand')
    if(n<2n)return n
    let x=1n
    while(x*x<n)x*=2n
    while(true){
      const z=(x+n/x)/2n
      if(z>=x)return x
      x=z
    }
  }
  const sqrt=([a,b])=>{
    const l=isqrt(a*B),h=isqrt(b*B)
    return [l,h*h===b*B?h:h+1n]
  }
  const dot=(a,b)=>I(BigInt(a[0])*BigInt(b[0])+BigInt(a[1])*BigInt(b[1]))
  const row=[[-1,1],[3,1],[-1,0],[3,2]]
  const H=[floor(B*HL,D),-floor(-B*HU,D)]
  function exponential(x){
    if(x[0]<0n||x[1]>4n*B)throw Error('series range')
    let term=I(1),sum=I(1)
    for(let n=1;n<=48;n++){
      term=div(mul(term,x),I(n))
      sum=plus(sum,term)
    }
    return plus(sum,[0n,2n*div(mul(term,x),I(49))[1]])
  }
  function M(z){
    const t=sqrt(dot(z,z)),e=exponential(mul(I(2),H,t))
    return mul(t,div(plus(e,I(-1)),plus(e,I(1))))
  }
  const v=row.map(([x,y],i)=>i<2?[x,y]:[-x,-y])
  const r=v.map(M),D2=v.map((z,i)=>div(dot(z,z),r[i]))
  const w=r.map((z,i)=>i<2?sqrt(z):minus(sqrt(z)))
  function pair(i,j){
    const p=[v[i][0]+v[j][0],v[i][1]+v[j][1]]
    const P=M(p), nu=plus(w[i],w[j])
    const F=plus(div(dot(p,v[i]),w[i]),div(dot(p,v[j]),w[j]),minus(mul(P,nu)))
    const G=minus(div(plus(dot(v[i],v[j]),mul(r[i],r[j])),mul(w[i],w[j])))
    const U=div(plus(F,minus(mul(nu,G))),plus(mul(nu,nu),minus(P)))
    return {F,G,P,U,A:plus(mul(nu,U),G)}
  }
  const d=[0,1,2,3],t=d.map(i=>d.map(j=>i===j?null:pair(i,j)))
  let R=I(0)
  for(let i=0;i<4;i++)for(let j=0;j<i;j++){
    let [k,l]=d.filter(z=>z!==i&&z!==j)
    const direct=mul(w[i],w[j],plus(D2[i],D2[j],minus(t[i][k].P),minus(t[i][l].P)))
    R=plus(R,direct)
    if(i<3){
      const a=t[i][j],b=t[k][l]
      R=plus(R,minus(mul(b.G,a.A)),minus(mul(b.F,a.U)))
    }
  }
  const delta=plus(...w)
  const derivative=plus(...w.map((z,i)=>div(plus(dot(v[i],v[i]),minus(mul(r[i],r[i]))),mul(I(2),z))))
  let excluded=0
  for(const a of row)for(const b of row)for(const c of row){
    const e=[a[0]+b[0]-c[0],a[1]+b[1]-c[1]]
    if(e[0]===0&&e[1]===0||row.some(z=>z[0]===e[0]&&z[1]===e[1]))continue
    const [l,h]=plus(sqrt(M(a)),sqrt(M(b)),minus(sqrt(M(c))),minus(sqrt(M(e))))
    if(l<=0n&&h>=0n)throw Error('possible quartic exit')
    excluded++
  }
  return {R,delta,derivative,B,excluded}
}

// Independent check with decimal integer intervals, alternating exponential
// enclosures, and the cubic equation at the outgoing mode.
function finiteB(L,U) {
  const unit=10n**42n
  function down(n,d){
    if(d===0n)throw Error('denominator')
    if(d<0n)return down(-n,-d)
    if(n>=0n)return n/d
    return -((-n+d-1n)/d)
  }
  const up=(n,d)=>-down(-n,d)
  function constant(n){let a=BigInt(n)*unit;return [a,a]}
  function plus(...z){return z.reduce((x,y)=>[x[0]+y[0],x[1]+y[1]])}
  function minus(x,y){return [x[0]-y[1],x[1]-y[0]]}
  function op(a,b,dividing){
    if(dividing&&b[0]<=0n&&b[1]>=0n)throw Error('zero interval')
    const lows=[],highs=[]
    for(let x of a)for(let y of b){
      const p=dividing?x*unit:x*y,q=dividing?y:unit
      lows.push(down(p,q));highs.push(up(p,q))
    }
    return [lows.reduce((s,t)=>s<t?s:t),highs.reduce((s,t)=>s>t?s:t)]
  }
  const mul=(...z)=>z.reduce((a,b)=>op(a,b,false))
  const div=(a,b)=>op(a,b,true)
  function root([a,b]){
    if(a<0n)throw Error('negative radical')
    function bracket(p){
      let lo=0n,hi=unit
      while(hi*hi<=p*unit)hi*=2n
      while(hi-lo>1n){
        let m=(hi+lo)/2n
        if(m*m<=p*unit)lo=m
        else hi=m
      }
      return [lo,hi]
    }
    return [bracket(a)[0],bracket(b)[1]]
  }
  const zero=constant(0),one=constant(1),two=constant(2)
  const H=[L*10n**24n,U*10n**24n]
  function exponentialNegative(x){
    if(x[0]<0n||x[1]>4n*unit)throw Error('Taylor domain')
    function series(n){
      let sum=one
      for(let j=n;j>0;j--)sum=minus(one,div(mul(x,sum),constant(j)))
      return sum
    }
    return [series(47)[0],series(48)[1]]
  }
  const vecSum=([u,v],[a,b])=>[u+a,v+b]
  const dot=([u,v],[a,b])=>constant(u*a+v*b)
  const mu=v=>{
    const r=root(dot(v,v)),q=exponentialNegative(mul(two,H,r))
    return mul(r,div(minus(one,q),plus(one,q)))
  }
  // Use the third original leg as target and interchange the incoming slots.
  const v=[[3,1],[-1,1],[-3,-2]],k=[-1,0]
  const M=v.map(mu),R=mu(k)
  const A=v.map((x,i)=>div(dot(x,x),M[i])),D=div(dot(k,k),R)
  const w=[root(M[0]),root(M[1]),minus(zero,root(M[2]))],target=root(R)
  let f=zero,g=zero,dotDelta=zero
  for(let l=0;l<3;l++){
    const i=(l+1)%3,j=(l+2)%3
    const p=vecSum(v[i],v[j]),P=mu(p),nu=plus(w[i],w[j])
    const E=plus(...[i,j].map(a=>div(minus(dot(p,v[a]),mul(P,M[a])),w[a])))
    const G=div(minus(zero,plus(dot(v[i],v[j]),mul(M[i],M[j]))),mul(w[i],w[j]))
    const U=div(minus(E,mul(nu,G)),minus(mul(nu,nu),P))
    const B=plus(G,mul(nu,U))
    f=plus(f,div(mul(B,minus(dot(k,v[l]),mul(R,M[l]))),w[l]),
         mul(U,minus(dot(k,p),mul(R,P))),
         mul(R,w[l],minus(plus(mu(vecSum(v[l],v[i])),mu(vecSum(v[l],v[j]))),plus(A[l],D))))
    g=minus(g,div(mul(U,plus(dot(v[l],p),mul(M[l],P))),w[l]))
    for(const a of [i,j])g=plus(g,mul(w[l],w[a],minus(P,A[a])))
  }
  for(let j=0;j<4;j++){
    const s=j<3?w[j]:minus(zero,target),a=j<3?v[j]:k
    dotDelta=plus(dotDelta,div(minus(dot(a,a),mul(s,s,s,s)),mul(two,s)))
  }
  const source=[v[0],v[1],k,[-v[2][0],-v[2][1]]]
  let excluded=0
  const sums=new Map()
  for(const a of source)for(const b of source){
    const z=vecSum(a,b),t=plus(root(mu(a)),root(mu(b)))
    if(!sums.has(z.join()))sums.set(z.join(),[])
    sums.get(z.join()).push(t)
  }
  for(const [s,list] of sums)for(const [x,y] of source){
    const [a,b]=s.split(',').map(Number),d=[a-x,b-y]
    if(d[0]===0&&d[1]===0||source.some(z=>z.join()===d.join()))continue
    const f=plus(root(mu([x,y])),root(mu(d)))
    for(const e of list){
      if(!(e[0]>f[1]||f[0]>e[1]))throw Error('pair match to a missing wave')
      excluded++
    }
  }
  return {excluded,delta:minus(plus(...w),target),derivative:dotDelta,R:div(minus(f,mul(target,g)),target),B:unit}
}

function validate(f,L=119474205615703228n,U=119474205615703229n){
  const lo=f(L,L),hi=f(U,U),mid=f(L,U)
  const {B,R,derivative,excluded}=mid
  if(!(lo.delta[1]<0n&&hi.delta[0]>0n))throw Error('unbracketed')
  if(!(1000n*derivative[0]>152n*B&&1000n*derivative[1]<153n*B))
    throw Error('derivative')
  if(!(1000n*R[0]>-204024n*B&&1000n*R[1]<-204023n*B))throw Error('coefficient')
  if(excluded!==28)throw Error('external triples')
  return {unitDenominator:String(B),left:lo.delta.map(String),right:hi.delta.map(String),
          derivative:derivative.map(String),polarized:R.map(String),excluded}
}
function allFiniteTests(){
  const output={}
  for(const f of [finiteA,finiteB]){
    output[f.name]=validate(f)
    let killed=false
    try{validate(f,119474205615703229n,119474205615703230n)}
    catch(e){if(e.message!=='unbracketed')throw e;killed=true}
    if(!killed)throw Error('depth mutation survived')
  }
  return output
}

console.log(JSON.stringify(allFiniteTests(),null,2))

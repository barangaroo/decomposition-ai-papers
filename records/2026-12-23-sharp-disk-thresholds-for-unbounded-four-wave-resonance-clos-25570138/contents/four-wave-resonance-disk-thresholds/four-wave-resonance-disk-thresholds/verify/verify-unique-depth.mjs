// Enclose all endpoint values by positive exponential series using
// integers in units of 2^-112. Every division is rounded outwards.
function endpointA(j) {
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
  const HL=j,HU=j,D=10000n
  const H=[floor(B*HL,D),-floor(-B*HU,D)]
  function exponential(x){
    if(x[0]<0n||x[1]>10n*B)throw Error('series range')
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

  const values=row.map(z=>{
    const q=dot(z,z),r=sqrt(q),m=M(z)
    if(j===0n)return {norm:r}
    const w=sqrt(m)
    return {norm:div(w,sqrt(H)),w,deep:sqrt(r),dw:div(plus(q,minus(mul(m,m))),mul(I(2),w))}
  })
  return values
}

// Independent check with decimal integer intervals, alternating exponential
// enclosures, evaluating at scalar endpoints.
function endpointB(j) {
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
  const H=[j*10n**38n,j*10n**38n]
  function exponentialNegative(x){
    if(x[0]<0n||x[1]>10n*unit)throw Error('Taylor domain')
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

  return [2,10,1,13].map(m=>{
    const r=root(constant(m)),x=exponentialNegative(mul(two,H,r))
    if(j===0n)return {norm:r}
    const t=div(minus(one,x),plus(one,x))
    const w=root(mul(r,t))
    return {norm:root(div(mul(r,t),H)),w,deep:root(r),dw:div(mul(constant(m),two,x),mul(w,plus(one,x),plus(one,x)))}
  })
}

function globalCheck(endpoint){
  // j is the endpoint in units of 10^-4. On each cell enclose the sum
  // by taking the unfavorable endpoint for each individual summand.
  let n=0,left=endpoint(0n)
  function walk(start,finish,step,key,ascending,wantPositive){
    for(let j=start+step;j<=finish;j+=step){
      const right=endpoint(BigInt(j))
      let low=ascending?left:right,high=ascending?right:left
      const gap=wantPositive?
        low[0][key][0]+low[1][key][0]-high[2][key][1]-high[3][key][1]:
        low[2][key][0]+low[3][key][0]-high[0][key][1]-high[1][key][1]
      if(gap<=0n)throw Error('gap at '+j+' for '+key)
      n++;left=right
    }
  }
  walk(0,1000,10,'norm',false,false)
  walk(1000,1500,2,'dw',false,true)
  walk(1500,2500,5,'w',true,true)
  walk(2500,4500,25,'w',true,true)
  walk(4500,12500,100,'w',true,true)
  if(left[0].w[0]+left[1].w[0]<=left[2].deep[1]+left[3].deep[1])throw Error('tail')
  return n
}
const cellsA=globalCheck(endpointA),cellsB=globalCheck(endpointB)
if(cellsA!==710||cellsB!==710)throw Error('grid')
console.log({cellsA,cellsB})

// Exact proof by closure and constructive certificates. Standard JavaScript.
function kinematic(mutation = '') {
  function check(test, reason) { if (!test) throw new Error(reason) }
  const pow4=n=>n*n*n*n
  function root(n){
    let l=0,h=1
    while(h*h<=n)h*=2
    while(h>l+1){
      const m=(h+l)>>1
      if(m*m<=n)l=m
      else h=m
    }
    return l
  }
  const mod = 1000000, id = ([x,y]) => mod*x+y
  const sq = ([x,y]) => x*x+y*y
  const lower = new Map(), shells = new Map(), classes = new Map()
  function add(q,n,x,y) {
    const v=[x,y,n]
    check(sq(v)===q*pow4(n) && q>0 && Math.abs(x)<7000 && Math.abs(y)<7000,'bound or radius')
    if (!classes.has(q)) classes.set(q,[])
    if (!shells.has(sq(v))) shells.set(sq(v),[])
    classes.get(q).push(v); shells.get(sq(v)).push(v); lower.set(id(v),v)
  }
  const indices=[1,2,3,4,5,6,7,8,9,12,13,14,18,19,20,21,24,26,27,28,36,37,39,42,43,49,54,63,67,81]
  if(mutation==='closure') indices.pop()
  for(let q=1;q<8192;q++) {
    let fourthFree=true
    for(let p=2;pow4(p)<=q;p++) if(q%(pow4(p))===0) fourthFree=false
    if(!fourthFree) continue
    let L=1
    while(q*pow4((L+1))<8192) L++
    const weights = q===1 ? indices : L===1 ? [1] : L<4 ? [1,2,3] :
        L===4 ? [1,2,3,4,6,7,9] : [1,2,3,4,5,6,7,9]
    for(const n of weights) {
      const m=q*pow4(n)
      for(let x=0; x*x<=m; x++) {
        const y=root(m-x*x)
        if(x*x+y*y!==m) continue
        if(q===1 && [26,37,39].includes(n) && x*y!==0) continue
        for(const i of x ? [x,-x] : [0]) for(const j of y ? [y,-y] : [0]) add(q,n,i,j)
      }
    }
  }
  let start=0, max=0, tripleTests=0, exact=0
  for(let x=-90;x<=90;x++) for(let y=-90;y<=90;y++) {
    if(x*x+y*y>0 && x*x+y*y<8192) {
      check(lower.has(id([x,y])),'missing seed'); start++
    }
  }
  for (const v of lower.values()) max=Math.max(max,sq(v))
  // All three known modes of a scale quartet lie in the same fourth-power class.
  for (const [q,V] of classes) for (const [a,b,u] of V) for(const [c,d,v] of V)
    for(const [e,f,w] of V) {
      const t=u+v-w
      if(t<=0 || t===u || t===v) continue
      const z=[a+c-e,b+d-f]
      tripleTests++
      if(sq(z)===q*pow4(t)) {
        exact++
        check(lower.has(id(z)),'scale exit '+z)
      }
    }
  // For an angle quartet, one active chord translates one active mode.
  const bends=new Set()
  for(const V of shells.values()) for(const a of V) for(const b of V)
    if(a!==b) bends.add(id(a)-id(b))
  let attempts=0
  for(const n of [26,37,39]) {
    const m=pow4(n)
    for(let x=1;x*x<m;x++) {
      const y=root(m-x*x)
      if(x*x+y*y!==m) continue
      for(const i of [x,-x]) for(const j of [y,-y]) for(const a of shells.get(m)){
        attempts++
        check(!bends.has(id([i,j])-id(a)),'angular exit')
      }
    }
  }
  check(start===25740 && lower.size===27288 && max===6561*6561,'maximum')
  const reach=new Set(), orbit=([x,y])=> Math.min(Math.abs(x),Math.abs(y))*mod+Math.max(Math.abs(x),Math.abs(y))
  for(let x=0;x<=90;x++) for(let y=0;y<=x;y++)
    if(x*x+y*y && x*x+y*y<=8192) reach.add(orbit([x,y]))
  const s=(x,y,n=0)=>[x,y,n]
  function step(a,b,c,d) { // a+b=c+d. The new point is d.
    check(a[0]+b[0]===c[0]+d[0] && a[1]+b[1]===c[1]+d[1],'momentum')
    if(a[2]) {
      check(a[2]+b[2]===c[2]+d[2] &&
        [a,b,c,d].every(v=>v[2]>0 && sq(v)*pow4(a[2])===sq(a)*pow4(v[2])),'frequency')
    } else check(sq(a)===sq(d) && sq(b)===sq(c),'angle')
    check([a,b,c].every(z=>reach.has(orbit(z))),'parent')
    check(!reach.has(orbit(d)),'not a new shell orbit')
    reach.add(orbit(d))
  }
  const t=(a,b,c,d)=>step(...[a,b,c,d].map(x=>s(x,0,root(Math.abs(x)))))
  t(64,64,-16,144); t(144,144,-36,324); t(81,324,-36,441)
  t(36,144,-16,196); t(-16,441,25,400)
  step(s(400,0),s(34,62),s(50,-50),s(384,112))
  step(s(384,112),s(-32,64),s(32,-64),s(320,240))
  step(s(240,-320,20),s(240,320,20),s(-196,0,14),s(676,0,26))
  step(s(64,64,8),s(64,64,8),s(-16,-16,4),s(144,144,12))
  step(s(16,16,4),s(144,144,12),s(-9,-9,3),s(169,169,13))
  step(s(169,169),s(-37,-81),s(-89,-3),s(221,91))
  step(s(676,0),s(-221,91),s(-169,-169),s(624,260))
  step(s(260,-624,26),s(260,624,26),s(-441,0,21),s(961,0,31))
  t(-25,961,36,900); t(400,400,900,-100)
  const seed=[3,4,5,6,7,8,10]
  check(seed.every(x=>reach.has(orbit([x*x,0]))),'axis seed')
  const sequence=[[9,3,6,6,9],[12,4,8,8,12],[18,6,12,12,18],[21,6,9,18,21],
    [15,5,10,10,15],[14,4,6,12,14],[20,4,5,20,21],[30,10,20,20,30],
    [35,10,15,30,35],[39,10,14,35,39],[36,9,12,36,39],[42,12,18,36,42],
    [40,8,10,40,42],[49,14,21,42,49],[24,15,24,40,49],[28,8,12,24,28],
    [45,15,30,30,45],[57,18,30,45,57],[56,7,8,56,57],[60,20,40,40,60],[70,20,30,60,70]]
  if(mutation==='scale') sequence.pop()
  const solved=new Set(seed)
  for(const [out,a,b,c,d] of sequence){
    check(a+d===b+c && d*d-a*a===b*b+c*c,'line identities')
    const Q=[a,b,c,d]
    check(Q.filter(x=>x===out).length===1 && !solved.has(out) &&
          Q.every(x=>x===out||solved.has(x)),'line dependency')
    solved.add(out)
  }
  check(seed.every(z=>solved.has(3*z)&&solved.has(7*z)) && Math.max(...solved)===70,'line scaling')
  return {start,closureBound:lower.size,maxSquared:max,tripleTests,exact,chords:bends.size,attempts,seedSteps:15,repeatSteps:sequence.length}
}

// Direct test on a proposed finite closed set. All tests use safe integers.
function closedDisk(extra, mutate=false) {
  const cap = 799999, D = 1000000
  const key = (x,y) => x*D+y, sq = (x,y) => x*x+y*y
  const fail = (ok, msg) => { if (!ok) throw Error(msg) }
  const gcd = (a,b) => b===0 ? a : gcd(b,a%b)
  const fourth = n => n*n*n*n
  const all = new Set(), groups = new Map(), rings = new Map()
  let size = 0, tail = 0, peak = 0, tested = 0, exits = 0, angleTests = 0
  // A point is specified by its unique D4 representative x >= y >= 0.
  function add(x,y,n,q) {
    const r=sq(x,y)
    fail(Number.isInteger(x) && Number.isInteger(y) && 0<x && x<=50000 && 0<=y && y<=x && r===q*fourth(n) &&
         n>0 && n<=76 && 81*q<=cap && Number.isInteger(n) && Number.isInteger(q),'index')
    for(let d=2;fourth(d)<=q;d++) fail(q%fourth(d)!==0,'fourth power')
    if(!groups.has(q))groups.set(q, {reps:[],points:[]})
    if(!rings.has(r) && r>cap)rings.set(r,[])
    const group=groups.get(q)
    group.reps.push({x,y,n})
    for(const [a,b] of x===y ? [[x,y]] : [[x,y],[y,x]])
      for(const i of a?[a,-a]:[0])for(const j of b?[b,-b]:[0]) {
        const code=key(i,j)
        fail(!all.has(code),'duplicate')
        all.add(code)
        group.points.push({x:i,y:j,n})
        if(r>cap){rings.get(r).push([i,j]);tail++}
      }
    peak=Math.max(peak,r)
  }
  for(let x=1;x*x<=cap;x++)for(let y=0;y<=x && sq(x,y)<=cap;y++){
    size+=x===y||!y ? 4:8
    let q=sq(x,y),n=1
    for(let p=2;fourth(p)<=q;p++)while(q%fourth(p)===0) { q/=fourth(p); n*=p }
    // If 81q exceeds cap, weights 1 and 2 can only generate weight
    // 3 by equality in the triangle inequality. Such quartets vanish.
    if(81*q<=cap)add(x,y,n,q)
  }
  for(const [x,y,n,q] of extra){
    fail(sq(x,y)>cap,'extra mode in disk')
    if(mutate && n===76 && q===65)continue
    add(x,y,n,q)
  }
  for(const [q,{reps,points}] of groups){
    // Rotate and reflect the first input into the fundamental sector.
    const values=Array.from({length:153},(_,n)=>q*fourth(n))
    for(const a of reps) for(const b of points){
      const x=a.x+b.x, y=a.y+b.y, w=a.n+b.n
      for(let j=0;j<points.length;j++){
        const c=points[j], t=w-c.n
        if(t<=0 || t===a.n || t===b.n)continue
        tested++
        const u=x-c.x, v=y-c.y
        if(sq(u,v)!==values[t])continue
        if(a.x*b.y===a.y*b.x && a.x*c.y===a.y*c.x)continue
        exits++
        if(!all.has(key(u,v)))throw Error('unclosed scale '+[u,v,q,t])
      }
    }
  }
  const chords=new Set()
  for(const ring of rings.values())for(const a of ring)for(const b of ring)
    chords.add(key(a[0]-b[0],a[1]-b[1]))
  // For odd-odd displacements the closest allowed midpoint is half
  // a primitive perpendicular. Even-even displacements admit zero.
  function inDisk(x,y){
    if((x+y)%2!==0)return false
    if(x%2===0)return sq(x,y)<=4*cap
    const h=gcd(Math.abs(x),Math.abs(y))
    return sq(x,y)+sq(x/h,y/h)<=4*cap
  }
  for(const [r,ring] of rings){
    let y=50000
    for(let x=0;x*x<=r;x++){
      while(sq(x,y)>r)y--
      if(y<0 || x>y)break
      if(sq(x,y)!==r || all.has(key(x,y)))continue
      for(const [a,b] of ring){
        angleTests++
        if(inDisk(x-a,y-b)||chords.has(key(x-a,y-b)))throw Error('unclosed angle '+[x,y])
      }
    }
  }
  fail(size===2513232 && tail===6420 && peak===2168541440,'counts')
  return {size,tail,peak,classes:groups.size,tested,noncollinearHits:exits,
          chords:chords.size,angleTests}
}

// Enclose the polarized fourth order Hamiltonian coefficient using
// integers in units of 2^-112. Every division is rounded outwards.
function hamiltonianInterval(row) {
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
  const v=row.map(([x,y],i)=>i<2?[x,y]:[-x,-y])
  const r=v.map(z=>sqrt(dot(z,z)))
  const w=r.map((z,i)=>i<2?sqrt(z):minus(sqrt(z)))
  function pair(i,j){
    const p=[v[i][0]+v[j][0],v[i][1]+v[j][1]]
    const P=sqrt(dot(p,p)), nu=plus(w[i],w[j])
    const F=plus(div(dot(p,v[i]),w[i]),div(dot(p,v[j]),w[j]),minus(mul(P,nu)))
    const G=minus(div(plus(dot(v[i],v[j]),mul(r[i],r[j])),mul(w[i],w[j])))
    const U=div(plus(F,minus(mul(nu,G))),plus(mul(nu,nu),minus(P)))
    return {F,G,P,U,A:plus(mul(nu,U),G)}
  }
  const d=[0,1,2,3],t=d.map(i=>d.map(j=>i===j?null:pair(i,j)))
  let R=I(0)
  for(let i=0;i<4;i++)for(let j=0;j<i;j++){
    let [k,l]=d.filter(z=>z!==i&&z!==j)
    const direct=mul(w[i],w[j],plus(r[i],r[j],minus(t[i][k].P),minus(t[i][l].P)))
    R=plus(R,direct)
    if(i<3){
      const a=t[i][j],b=t[k][l]
      R=plus(R,minus(mul(b.G,a.A)),minus(mul(b.F,a.U)))
    }
  }
  return R
}

// Replay the interaction tree from the given disk, check every parent and
// interval enclosure, and recover the codes used in the closure test.
function replayIntervals(w, opts={}) {
  const demand=(ok,message)=>{if(!ok)throw Error(message)}
  // The core must be exactly 20 distinct nonzero integral orbits of class 5:
  // representatives x>=y>=0 with x*x+y*y = 5 n^4.
  demand(Array.isArray(w.core)&&w.core.length===20,'core size')
  const coreSeen=new Set()
  for(const v of w.core){
    demand(Array.isArray(v)&&v.length===2&&v.every(Number.isInteger),'core integrality')
    const [x,y]=v
    demand(x>=y&&y>=0&&x>0,'core representative')
    const m=x*x+y*y
    demand(m%5===0,'core class')
    const n=Math.round(Math.sqrt(Math.sqrt(m/5)))
    demand(5*n*n*n*n===m && n>0,'core class')
    demand(!coreSeen.has(x+','+y),'core duplicate')
    coreSeen.add(x+','+y)
  }
  const code=([x,y])=>[Math.max(Math.abs(x),Math.abs(y)),Math.min(Math.abs(x),Math.abs(y))].join(',')
  const square=([x,y])=>x*x+y*y
  let tested=0, scale=0, largest=0, worstDen=0n
  function decompose(v){
    let q=square(v),n=1
    for(let p=2;p*p*p*p<=q;p++) while(q%(p*p*p*p)===0){q/=p*p*p*p;n*=p}
    return [n,q]
  }
  const forbidden=hamiltonianInterval([[4,0],[4,0],[9,0],[-1,0]])
  demand(forbidden[0]<=0n && forbidden[1]>=0n,'zero calibration')
  const nonzero=hamiltonianInterval([[-9,0],[49,0],[20,15],[20,-15]])
  demand(nonzero[1]<0n,'trident calibration')
  function replay(proof,B,initial=[]){
    const active=new Set(initial.map(code)),extension=[]
    const has=v=>square(v)<=B||active.has(code(v))
    largest=0
    for(const flat of proof){
      demand(flat.length===8 && flat.every(x=>Number.isInteger(x)&&Math.abs(x)<=50000),'unsafe data')
      const q=[0,2,4,6].map(j=>flat.slice(j,j+2)),[a,b,c,d]=q
      demand(q.every(x=>square(x)>0),'zero mode')
      demand(a[0]+b[0]===c[0]+d[0] && a[1]+b[1]===c[1]+d[1],'momentum')
      const balance=new Map()
      for(let i=0;i<4;i++){
        const [n,f]=decompose(q[i])
        balance.set(f,(balance.get(f)||0)+(i<2?n:-n))
      }
      demand([...balance.values()].every(x=>x===0),'frequency')
      if(square(a)!==square(c)&&square(a)!==square(d))scale++
      demand(has(a)&&has(b)&&has(c)&&!has(d),'dependency')
      demand(d[0]>=d[1]&&d[1]>=0,'octant')
      let [lo,hi]=hamiltonianInterval(q)
      // Mutation hook for the stress test: halve the enclosed coefficient.
      if(opts.halve){lo=lo/2n;hi=hi/2n}
      demand(lo>0n||hi<0n,'zero in coefficient enclosure')
      const den=(BigInt(Math.max(...q.map(square)))<<112n)/(lo>0n?lo:-hi)+1n
      if(den>worstDen)worstDen=den
      largest=Math.max(largest,square(d))
      extension.push([...d,...decompose(d)]);tested++;active.add(code(d))
    }
    return {has,extension,peak:largest}
  }
  const low=replay(w.tail,799999)
  const high=replay(w.bridge,800000)
  demand(w.core.length>0&&w.core.every(high.has),'core not reached')
  const repeat=replay(w.cycle,0,w.core)
  for(const s of w.core)for(const l of [4,9])
    demand(repeat.has([s[0]*l,s[1]*l]),'dilation')
  demand(w.core.every(v=>square(v)<=repeat.peak),'peak')
  const normalizedLower='1/'+String(worstDen)
  // The published normalized lower bound for these rows.
  demand(normalizedLower==='1/37778','normalized coefficient bound '+normalizedLower)
  return {closed:closedDisk(low.extension),tested,scale,angles:tested-scale,
          bridgePeakSquared:high.peak,cyclePeakSquared:repeat.peak,normalizedLower}
}

export { kinematic, closedDisk, hamiltonianInterval, replayIntervals }

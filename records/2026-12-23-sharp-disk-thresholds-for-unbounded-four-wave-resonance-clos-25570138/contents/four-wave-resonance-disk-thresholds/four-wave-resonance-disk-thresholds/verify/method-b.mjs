// Independent verification using pair sums. No proposed closed set is supplied.
function independent(radiusSquared=8191, trial='') {
  function requireIt(ok,msg){ if(!ok)throw Error(msg) }
  const orbit=(x,y)=>[Math.max(Math.abs(x),Math.abs(y)),Math.min(Math.abs(x),Math.abs(y))].join(',')
  const seen=new Set(), classes=new Map(), grid=new Map()
  const key=(x,y)=>x*1000000+y
  function point(q,n,x,y){
    let o=orbit(x,y)
    if(!classes.has(q))classes.set(q,new Map())
    let modes=classes.get(q)
    if(!modes.has(n))modes.set(n,[])
    modes.get(n).push({x,y,n,o})
    if(x*x+y*y<=radiusSquared)seen.add(o)
  }
  let start=0
  for(let x=0;x*x<=radiusSquared;x++)for(let y=0;y<=x && x*x+y*y<=radiusSquared;y++){
    let q=x*x+y*y; if(!q)continue
    let s=1
    for(let p=2;p*p*p*p<=q;p++)while(q%(p*p*p*p)===0){q/=p*p*p*p;s*=p}
    if(!grid.has(q))grid.set(q,0)
    grid.set(q,Math.max(grid.get(q),s))
    start+=y===0||x===y?4:8
  }
  for(let [q,first] of grid) {
    const M=q===1?168:q===2?24:first===1?1:20
    for(let n=1;n<=M;n++){
      const a=q*n*n*n*n
      let y=0
      for(let x=0;x*x<=a;x++){
        if(!x){while((y+1)*(y+1)<=a)y++}
        while(x*x+y*y>a)y--
        if(x>y)break
        if(x*x+y*y!==a)continue
        const cycle=(p,r)=>{point(q,n,p,r);point(q,n,-r,p);point(q,n,-p,-r);point(q,n,r,-p)}
        cycle(x,y)
        if(x && x!==y) cycle(y,x)
      }
    }
  }
  const rules=new Map(),rings=[]
  for(const [q,U] of classes){
    rings.push(...U.values())
    if(U.size<2) continue
    const N=Math.max(...U.keys())
    for(let sum=2;sum<=2*N;sum++){
      const pairs=new Map()
      for(let i=1;2*i<=sum;i++){
        const j=sum-i
        if(!U.has(i)||!U.has(j))continue
        for(const p of U.get(i))for(const r of U.get(j)){
          let x=p.x+r.x,y=p.y+r.y
          if(y<0||x<y||x===0)continue
          let t=key(x,y),from=pairs.get(t)
          if(!from)pairs.set(t,from=[])
          for(let [a,b] of from){
            if(a.n===p.n)continue
            const row=[a.o,b.o,p.o,r.o].sort()
            rules.set(row.join('|'),row)
          }
          from.push([p,r])
        }
      }
    }
  }
  function sizes(){
    let count=0,max2=0
    for(let o of seen){
      const [x,y]=o.split(',').map(Number)
      count+= !y||x===y ? 4:8;max2=Math.max(max2,x*x+y*y)
    }
    return {count,max2}
  }
  requireIt(sizes().count===start,'initialization')
  let rounds=0, saturated=false
  while(++rounds<128){
    const before=seen.size
    for(const rule of rules.values()){
      const inactive=rule.filter(o=>!seen.has(o))
      if(inactive.length===1)seen.add(inactive[0])
    }
    let chords=new Set(),partial=[]
    for(const circle of rings){
      const alive=circle.filter(p=>seen.has(p.o))
      if(!alive.length)continue
      for(const p of alive) for(const r of alive) chords.add(key(p.x-r.x,p.y-r.y))
      if(alive.length<circle.length)partial.push([alive,circle.filter(p=>!seen.has(p.o))])
    }
    for(const [active,missing] of partial)
      for(const s of missing)for(const p of active)
        if(chords.has(key(s.x-p.x,s.y-p.y))){seen.add(s.o);break}
    if(seen.size===before){saturated=true;break}
    if(radiusSquared===8192 && seen.has('100,0'))break
  }
  if(radiusSquared===8191) {
    requireIt(saturated,'closure')
    for(const [q,U] of classes) {
      let last=0
      for(let [n,V] of U)if(V.some(p=>seen.has(p.o))) last=Math.max(last,n)
      requireIt(2*last-1<=Math.max(...U.keys()),'truncated class '+q+' at '+last)
    }
    requireIt(sizes().count===27288 && sizes().max2===43046721 && !seen.has('100,0'),'lower result')
  } else if(radiusSquared===8192) {
    requireIt(seen.has('100,0'),'bridge')
    const initial=[3,4,5,6,7,8,10]
    requireIt(initial.every(n=>seen.has(orbit(n*n,0))),'seed')
    if(trial==='remove')initial.splice(0,initial.length,3,6)
    // Enumerate all signed collinear four-wave resonance pairs up to weight 70.
    const bank=new Map(), edges=[]
    for(let i=1;i<=70;i++)for(let j=i;j<=70;j++)for(let si of [-1,1])for(let sj of [-1,1]){
      const k=(i+j)*100000+si*i*i+sj*j*j
      if(!bank.has(k))bank.set(k,[])
      for(let [a,b] of bank.get(k)) if(a!==i)edges.push([a,b,i,j])
      bank.get(k).push([i,j])
    }
    const live=new Set(initial)
    for(let t=0;t<70;t++)for(const e of edges)for(let j=0;j<4;j++)
      if(e.every((x,k)=>k===j||live.has(x)))live.add(e[j])
    requireIt(initial.every(n=>live.has(3*n)&&live.has(7*n)),'replication')
  }
  return {start,rounds,saturated, ...sizes(), axis10:seen.has('100,0'),ruleCount:rules.size}
}

// Independent lower-side test. Match equal pair sums on lattice circles.
// This program takes only unsigned coordinates for the proposed extra modes.
function pairAudit(additions, mutation=false) {
  const B=800000, code=(x,y)=>1000003*x+y
  const radius=(x,y)=>x*x+y*y, fourth=x=>(x*x)*(x*x)
  function assert(condition,why){if(!condition)throw Error(why)}
  const extra=new Set(), indexed=new Map()
  for(let [a,b] of additions){
    let m=radius(a,b), t=1
    for(let i=1;fourth(i)<=m;i++) if(m%fourth(i)===0)t=i
    const f=m/fourth(t)
    if(mutation&&a===46208&&b===5776)continue
    assert(0<f && f*81<B && a>=b && b>=0 && a<=50000 && t<=76 && m>=B,'point')
    indexed.set(f,Math.max(t,indexed.get(f)||0))
    extra.add(code(a,b))
  }
  function has(x,y){
    let a=Math.abs(x),b=Math.abs(y)
    return radius(x,y)<B||extra.has(code(Math.max(a,b),Math.min(a,b)))
  }
  const reached=[],gaps=[],used=new Set()
  let checked=0, possible=0, collisions=0, extension=0, chordChecks=0, chordMax=0
  // Generate a complete table of all relevant circles. No sum-of-two-squares
  // theorem is assumed. A fourth power free class with t_max <=2 is inert.
  for(let f=1;81*f<B;f++){
    let good=true
    for(let d=2;fourth(d)<=f;d++)if(f%fourth(d)===0)good=false
    if(!good)continue
    let M=indexed.get(f)||1
    while(f*fourth(M+1)<B)M++
    const live=[[]],dead=[[]]
    let count=0
    for(let t=1;t<2*M;t++){
      const r=f*fourth(t)
      assert(Number.isSafeInteger(4*r) && r<40000000000,'bound')
      // Integer two-pointer traversal of the first octant.
      let a=1
      while(a*a<r)a*=2
      let b=0,ok=[],missing=[]
      while(a>=b){
        const v=a*a+b*b
        if(v>r){a--;continue}
        if(v<r){b++;continue}
        const flag=has(a,b)
        if(flag&&r>=B)used.add(code(a,b))
        let arr=flag?ok:missing
        const rot=(x,y)=>arr.push([x,y],[y,-x],[-x,-y],[-y,x])
        rot(a,b)
        if(a!==b&&b>0)rot(b,a)
        b++;a--
      }
      if(ok.length&&r>=B){
        reached.push(ok);extension+=ok.length
        for(let q of missing)if(q[0]>=q[1]&&q[1]>=0)gaps.push([q,ok])
      }
      if(ok.length)count++
      live.push(ok);dead.push(missing)
    }
    if(!count)continue
    checked++
    for(let t=2;t<=2*M;t++){
      const lookup=new Map()
      for(let u=Math.max(1,t-M);2*u<=t;u++){
        for(let [x,y] of live[u])for(let [z,w] of live[t-u]){
          let a=x+z,b=y+w
          if(a<b||b<0||a===0)continue
          // A pair having opposite momenta has equal lengths. If the
          // other pair sums to zero too, this must be an angle resonance.
          const k=code(a,b),entry=[u,x*b-y*a===0]
          if(!lookup.has(k))lookup.set(k,[entry])
          else lookup.get(k).push(entry)
        }
      }
      if(!lookup.size)continue
      for(let u=1;u<=M && u<t;u++){
        for(let [x,y] of live[u])for(let [z,w] of dead[t-u]){
          let a=x+z,b=y+w
          if(a<b||b<0||a===0)continue
          possible++
          const matches=lookup.get(code(a,b))
          if(matches)for(const [i,col] of matches){
            if(i===u||i===t-u)continue
            collisions++
            if(!col||x*b!==y*a)throw Error('nonzero candidate exits '+[f,t-u,z,w])
          }
        }
      }
    }
  }
  assert(used.size===extra.size,'extra coverage')
  // For each missing direction, test the actual integer points in the
  // initial disk by solving h dot p = |h|^2/2. Test all other helper pairs.
  const diffs=new Set()
  for(const L of reached)for(const [x,y] of L) for(const [z,w] of L)
    diffs.add(code(x-z,y-w))
  for(const [[u,v],L] of gaps)for(const [x,y] of L){
    let a=u-x,b=v-y
    chordChecks++
    assert(!diffs.has(code(a,b)),'extra chord')
    if(!b)[a,b]=[b,a]
    for(let j=-894;j<=894;j++){
      const h=a*a+b*b-2*a*j
      assert(Number.isSafeInteger(h),'unsafe chord integer')
      if(Math.abs(h)>chordMax)chordMax=Math.abs(h)
      if(h%(2*b)===0){
        const rr=radius(j,h/(2*b))
        assert(Number.isSafeInteger(rr),'unsafe chord radius')
        if(rr>chordMax)chordMax=rr
        if(rr<B)throw Error('initial chord')
      }
    }
  }
  assert(extension===6420 && extra.size===849,'completion')
  return {checked,possible,collisions,extension,chordChecks,chordMax}
}

// Independent calculation from the cubic solvability condition in the
// two evolution equations. Work in F_p[i] for a prime p congruent to 3 mod 4.
// Every positive rational prime has a fixed fourth root chosen coherently.
function makeProjection(p=1000000007n){
  if(p<3n||p%4n!==3n)throw Error('bad modulus')
  for(let d=2n;d*d<=p;d++)if(p%d===0n)throw Error('composite')
  const zero=[0n,0n], one=[1n,0n]
  const same=(u,v)=>(u[0]-v[0])%p===0n&&(u[1]-v[1])%p===0n
  const scalar=n=>[BigInt(n)%p,0n]
  const neg=([a,b])=>[-a,-b]
  const add=(...v)=>v.reduce(([a,b],[c,d])=>[(a+c)%p,(b+d)%p])
  const sub=(a,b)=>add(a,neg(b))
  const times=(...v)=>v.reduce(([a,b],[c,d])=>[(a*c-b*d)%p,(a*d+b*c)%p])
  const sq=a=>times(a,a)
  const power=(e,n)=>{
    let a=1n
    for(;n;n>>=1n,e=e*e%p)if(n%2n)a=a*e%p
    return a
  }
  const over=(x,[a,b])=>{
    const n=(a*a+b*b)%p
    if(!n)throw Error('denominator vanished')
    return times(x,[a,-b],scalar(power(n,p-2n)))
  }
  const roots=new Map()
  function factorRoot(d){
    if(roots.has(d))return roots.get(d)
    const t=BigInt(d)%p
    if(!t)throw Error('prime is zero')
    const r=power(t,(p+1n)/4n)
    const l=power(r*r%p===t?r:(r*((p+1n)/2n))%p,(p+1n)/4n)
    const z=[l,r*r%p===t?0n:l]
    if(!same(sq(sq(z)),scalar(t)))throw Error('fourth root')
    roots.set(d,z)
    return z
  }
  const radical=new Map([[0,zero]])
  function fourthRoot(n){
    if(radical.has(n))return radical.get(n)
    if(!Number.isSafeInteger(n)||n<1)throw Error('radicand')
    let m=n,value=one
    for(let d=2;d*d<=m;d++)while(m%d===0){
      value=times(value,factorRoot(d));m/=d
    }
    if(m>1)value=times(value,factorRoot(m))
    if(!same(sq(sq(value)),scalar(n)))throw Error('bad radical')
    radical.set(n,value)
    return value
  }
  const norm2=([a,b])=>a*a+b*b
  const dot=([a,b],[c,d])=>scalar(a*c+b*d)
  const total=(u,v)=>[u[0]+v[0],u[1]+v[1]]
  const length=v=>sq(fourthRoot(norm2(v)))
  return function nonzero(row){
    for(const [x,y] of row)
      if(!Number.isInteger(x)||!Number.isInteger(y)||Math.max(Math.abs(x),Math.abs(y))>50000)
        throw Error('coordinate bound')
    const k=[row[0],row[1],[-row[2][0],-row[2][1]]],out=row[3]
    const w=k.map((z,i)=>i===2?neg(fourthRoot(norm2(z))):fourthRoot(norm2(z)))
    const r=k.map(length), omega=fourthRoot(norm2(out)), R=length(out)
    if(!same(add(...w),omega))throw Error('sum of frequencies')
    let f=zero,g=zero
    for(let l=0;l<3;l++){
      const i=(l+1)%3,j=(l+2)%3
      const m=total(k[i],k[j]),P=length(m),nu=add(w[i],w[j])
      let B=zero,C=zero
      for(const [a,b] of [[i,j],[j,i]]){
        B=add(B,over(sub(dot(m,k[b]),times(P,r[b])),w[b]))
      }
      C=neg(over(add(dot(k[i],k[j]),times(r[i],r[j])),times(w[i],w[j])))
      const u=over(sub(B,times(nu,C)),sub(sq(nu),P))
      const h=add(C,times(nu,u))
      f=add(f,over(times(h,sub(dot(out,k[l]),times(R,r[l]))),w[l]),
            times(u,sub(dot(out,m),times(R,P))),
            times(R,w[l],sub(add(length(total(k[l],k[i])),length(total(k[l],k[j]))),add(r[l],R))))
      g=sub(g,over(times(u,add(dot(k[l],m),times(r[l],P))),w[l]))
      for(const a of [i,j])g=add(g,times(w[l],w[a],sub(P,r[a])))
    }
    return !same(f,times(omega,g))
  }
}

// Separate replay, with all eight symmetries expanded and frequencies
// decided by the fourth root ratio test. Check the evolution equations.
function replayField(w,prime){
  const requireIt=(p,s)=>{if(!p)throw Error(s)}
  // Exactly 20 distinct nonzero integral class-5 orbit representatives.
  requireIt(Array.isArray(w.core)&&w.core.length===20,'core size')
  const coreKeys=new Set()
  for(const v of w.core){
    requireIt(Array.isArray(v)&&v.length===2&&v.every(Number.isInteger),'core integrality')
    const a=Math.max(Math.abs(v[0]),Math.abs(v[1])),b=Math.min(Math.abs(v[0]),Math.abs(v[1]))
    requireIt(a>0,'core zero vector')
    const m=a*a+b*b
    let n=1
    while(5*(n+1)*(n+1)*(n+1)*(n+1)<=m)n++
    requireIt(5*n*n*n*n===m,'core class')
    requireIt(!coreKeys.has(a+','+b),'core duplicate')
    coreKeys.add(a+','+b)
  }
  const allowed=makeProjection(prime)
  requireIt(!allowed([[4,0],[4,0],[-1,0],[9,0]]),'zero calibration')
  requireIt(allowed([[-9,0],[49,0],[20,15],[20,-15]]),'trident calibration')
  let store, N, steps=0, tail=[]
  const id=(a,b)=>a+b*200003
  const know=(a,b)=>a*a+b*b<N||store.has(id(a,b))
  function mark(a,b){
    for(let t=0;t<4;t++){store.add(id(a,b));store.add(id(b,a));[a,b]=[-b,a]}
  }
  function match(x,y){
    // A quotient of positive integers is a rational fourth power
    // exactly when numerator and denominator reduce to fourth powers.
    let a=x,b=y
    while(b!==0){let c=a%b;a=b;b=c}
    function root(d){
      let l=1,h=512
      while(l<h){
        let t=(l+h)>>1
        if((t*t)*(t*t)>=d)h=t
        else l=t+1
      }
      return (l*l)*(l*l)===d?l:0
    }
    return [root(x/a),root(y/a)]
  }
  function run(rows,bound,init=[]){
    N=bound;store=new Set()
    for(let z of init)mark(...z)
    let top=0
    for(let [u,v,s,t,x,y,r,h] of rows){
      const i=u+s-x,j=v+t-y
      requireIt(i===r&&j===h,'missing vector')
      requireIt(know(u,v)&&know(s,t)&&know(x,y)&&!know(i,j),'parents')
      const n=[u*u+v*v,s*s+t*t,x*x+y*y,i*i+j*j]
      requireIt(n.every(a=>a>0&&a<5000000001&&Number.isSafeInteger(a)),'radius')
      if(!((n[0]===n[2]&&n[1]===n[3])||(n[0]===n[3]&&n[1]===n[2]))){
        const [[A,a],[B,b],[C,c]]=n.slice(1).map(m=>match(m,n[0]))
        requireIt(A*a*B*b*C*c!==0 && a*b*c+A*b*c===B*a*c+C*a*b,'fourth root ratios')
      }
      requireIt(allowed([[u,v],[s,t],[x,y],[i,j]]),'projection')
      mark(i,j);steps++
      if(bound===800000)tail.push([i,j])
      top=Math.max(top,n[3])
    }
    return top
  }
  const frozenPeak=run(w.tail,800000)
  const more=store.size
  const bridgePeak=run(w.bridge,800001)
  requireIt(w.core.every(z=>know(...z)),'reach core')
  const peak=run(w.cycle,0,w.core)
  requireIt(w.core.length>0,'empty core')
  for(const [a,b] of w.core)for(const k of [2,3])
    requireIt(know(k*k*a,k*k*b),'replication')
  return {steps,more,frozenPeak,bridgePeak,peak,lower:pairAudit(tail)}
}

export { independent, pairAudit, makeProjection, replayField }

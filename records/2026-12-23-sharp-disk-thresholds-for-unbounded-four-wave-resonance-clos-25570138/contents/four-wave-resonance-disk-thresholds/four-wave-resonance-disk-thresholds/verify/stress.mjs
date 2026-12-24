import w from './witness.mjs'
import { kinematic, closedDisk, hamiltonianInterval, replayIntervals } from './method-a.mjs'
import { independent, pairAudit, makeProjection, replayField } from './method-b.mjs'

function stress(w) {
  const report=[]
  function reject(name,fn,match) {
    try {fn()}catch(e) {
      if(!match.test(String(e.message)))throw e
      report.push([name,e.message])
      return
    }
    throw Error('mutant accepted '+name)
  }
  const extra=w.tail.map(row=>row.slice(6)),label=extra.map(([x,y])=>{
    let n=1,m=x*x+y*y
    for(let j=2;j*j*j*j<=m;j++)if(m%(j*j*j*j)===0)n=j
    return [x,y,n,m/(n*n*n*n)]
  })
  reject('missing weight 81',()=>kinematic('closure'),/scale exit/)
  reject('missing weight 70',()=>kinematic('scale'),/line scaling/)
  reject('pruned seed',()=>independent(8192,'remove'),/replication/)
  reject('missing 65-class shell',()=>closedDisk(label,true),/unclosed scale/)
  reject('missing 65-class orbit',()=>pairAudit(extra,true),/candidate exits/)
  const bad={...w,cycle:w.cycle.slice(0,-1)}
  reject('deleted last generation A',()=>replayIntervals(bad),/dilation/)
  reject('deleted last generation B',()=>replayField(bad),/replication/)
  const bad2={...w,tail:w.tail.map(r=>r.slice())}
  bad2.tail[0][0]++
  reject('one grid unit A',()=>replayIntervals(bad2),/momentum/)
  reject('one grid unit B',()=>replayField(bad2),/missing vector/)
  // A collinear scale quartet just outside the disk, (400,0)+(400,0)=(-100,0)+(900,0), has zero coefficient.
  const wrong={...w,tail:[[400,0,400,0,-100,0,900,0]]}
  reject('collinear zero A',()=>replayIntervals(wrong),/zero in coefficient/)
  reject('collinear zero B',()=>replayField(wrong),/projection/)
  reject('composite field',()=>makeProjection(15n),/composite/)
  const zeroCore={...w,core:[...w.core,[0,0]]}
  reject('appended zero core vector A',()=>replayIntervals(zeroCore),/core size/)
  reject('appended zero core vector B',()=>replayField(zeroCore),/core size/)
  const dupCore={...w,core:[...w.core.slice(0,19),w.core[0]]}
  reject('duplicated core orbit A',()=>replayIntervals(dupCore),/core duplicate/)
  reject('halved polarized coefficient',()=>replayIntervals(w,{halve:true}),/normalized coefficient bound 1\/75556/)
  const small=makeProjection(2147483647n)
  let rows=0
  for(const block of [w.tail,w.bridge,w.cycle])for(const row of block){
    const [a,b,c,d]=[0,2,4,6].map(i=>row.slice(i,i+2))
    for(const q of [[b,a,d,c],[c,d,a,b]]) {
      const [l,h]=hamiltonianInterval(q)
      if((l<=0n&&h>=0n)||!small(q))throw Error('permuted coefficient')
      rows++
    }
  }
  return {rejected:report,permutationTests:rows}
}
const results=stress(w)
console.log(JSON.stringify(results,null,2))

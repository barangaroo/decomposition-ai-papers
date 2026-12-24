import w from './witness.mjs'
import { kinematic, replayIntervals } from './method-a.mjs'
const results={geometry:kinematic(), gravity:replayIntervals(w)}
console.log(JSON.stringify(results,null,2))

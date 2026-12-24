import w from './witness.mjs'
import { independent, replayField } from './method-b.mjs'
const results={below:independent(), above:independent(8192), gravity:replayField(w)}
console.log(JSON.stringify(results,null,2))

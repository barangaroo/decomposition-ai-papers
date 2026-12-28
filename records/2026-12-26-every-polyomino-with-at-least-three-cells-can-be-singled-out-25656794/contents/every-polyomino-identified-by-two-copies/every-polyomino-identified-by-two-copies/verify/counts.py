"""Check the frames of Theorem 1 at counts above two: junctions, all placements of the target, area."""
from construct import *
from audit import contacts, all_shapes
from itertools import combinations
from collections import Counter
import random

def test(p,t):
    # Inspect literal adjacencies, all occurrences and all seams.
    F,data=construct(p,True,t)
    k=len(p)
    check(connected(F) and len(F)<=100*t*k*k,'bound',p,t)
    if k<=2:
        check(len(F)==k*t,'tiny');return 'tiny'
    if data is None:
        # The direct cases have one single contact at every attached block.
        orig,_=base_frame(p)
        for i in range(t-2):
            new=seam(orig,p)
            check(len(contacts(orig,new))==1 and not new & orig,'contact')
            orig|=new
        check(orig==F,'direct frame');return 'direct'
    old=data['F']
    S=data['special']
    B=data['block']
    known=matches(p,S)
    pairs=[a|b for a,b in combinations(known,2) if not a&b]
    check(pairs==[B] and len(contacts(F-B,B))==1,'B',p)
    used=set(old)
    for w,J,O in data['extra']:
        check(w in used and not (used&(J|O)) and not J&O,'overlap',p,w)
        check(O==move(data['arms'][0],w),'arm')
        check(J==move(S-mounted(data['stem'][-1],(0,-1),data['V']),w),'one')
        check(len(contacts(used,J))==len(contacts(used,O))==1,'new edges',p)
        check(not contacts(O,J),'touching arms',p)
        check(contacts(used,J)[0][0]==w==contacts(used,O)[0][0],'wrong junction')
        used.update(O,J)
        U=move(mounted(data['stem'][-1],(0,-1),data['U']),w)
        known.add(frozenset(U))
    check(used==F,'components')
    # Compute all placements in the entire final frame, not just at the seams.
    check(matches(p,F)==known,'unexpected placement',p,t)
    return 'bent' if data['bent'] else 'straight'

def main():
    bound=int(sys.argv[1]) if len(sys.argv)>1 else 8
    for k,layer in all_shapes(bound):
        a=Counter()
        for p in sorted(layer):a[test(p,4)]+=1
        print(f'checked k={k} all {len(layer)} free shapes at count 4',dict(a),flush=True)
    hand=[
      '###/###/###', '###/#.#/###',
      '..##../.####./######/######/.####./..##../..#...',
      '.#.../###../.####/..#..', '.#.../.####/###../..#..',
      '#..../#..../#..../#..../#####', '###/..#/..#/..#/..#',
      '#######/..#..../..#..../..#....', '...#.../...#.../#######/...#.../...#...',
      '.....#./.....#./.....#./#######/.....#.', '########/##......','########/#.......',
      '#####/#...#/#.#.#/#...#/#####'.replace('#.#.#','#...#'),
    ]
    for s in hand:
        for t in (3,5,9):test(parse(s),t)
    print(f'COUNTS OK: all shapes through order {bound} at count 4, {len(hand)} selected shapes at counts 3, 5 and 9',flush=True)
if __name__=='__main__':main()

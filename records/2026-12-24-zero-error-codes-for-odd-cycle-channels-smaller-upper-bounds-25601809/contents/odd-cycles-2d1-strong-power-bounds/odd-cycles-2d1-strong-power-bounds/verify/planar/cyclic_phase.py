"""Phase histograms of distance-profile orbits and rational upper bounds for cos(2 pi k/9)."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def phase_distributions(character):
    """Count integer phase residues for each unsigned distance profile."""
    states = {(): [1,0,0,0,0,0,0,0,0]}
    for coordinate in character:
        new = {}
        for profile, counts in states.items():
            for distance in range(5):
                key = tuple(sorted((*profile, distance)))
                bucket = new.setdefault(key,[0]*9)
                choices = (0,) if distance == 0 else (distance, -distance)
                for step in choices:
                    for i,c in enumerate(counts):
                        bucket[(i+coordinate*step)%9] += c
        states = new
    return states


def cosines():
    denominator = 10**12
    upper = (denominator, 766044443119, 173648177667, -denominator//2, -939692620785)
    def cubic(x):
        return 8*x**3-6*x*denominator**2+denominator**3
    assert all(cubic(upper[i]-1)*cubic(upper[i]) < 0 for i in (1,2,4))
    assert upper[4]<-denominator//2<upper[2]-1<upper[2]<denominator//2<upper[1]-1
    return denominator,[upper[min(i,9-i)] for i in range(9)]

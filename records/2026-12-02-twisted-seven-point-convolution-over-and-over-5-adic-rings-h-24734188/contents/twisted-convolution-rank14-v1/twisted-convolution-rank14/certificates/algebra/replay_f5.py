"""Directly check the supplied formulas on all basis pairs, independently of the generator."""
from pathlib import Path
import json


def main():
    data = json.loads(Path(__file__).with_name("f5_twisted_rank14.json").read_text())
    assert set(data) == {"1","2","3","4"}
    for key, terms in data.items():
        twist = int(key)
        assert len(terms) == 14
        for a,w in terms:
            assert len(a) == len(w) == 7 and all(0 <= x < 5 for x in a+w)
        for i in range(7):
            for j in range(7):
                expected = [0]*7
                wraps, k = divmod(i+j,7)
                expected[k] = twist**wraps
                got = [sum(a[i]*a[j]*w[h] for a,w in terms) % 5 for h in range(7)]
                assert got == expected, (key,i,j,got,expected)
        print(f"F5 twist {key}: 14 terms, all 49 basis pairs pass")
    assert [pow(5,i,7) for i in range(1,7)] == [5,4,6,2,3,1]


if __name__ == '__main__':
    main()

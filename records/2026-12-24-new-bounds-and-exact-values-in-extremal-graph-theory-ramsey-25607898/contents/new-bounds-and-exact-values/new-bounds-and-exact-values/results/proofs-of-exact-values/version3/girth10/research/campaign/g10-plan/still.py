"""still.py EXTDIR : for each cell of implications.csv, which assumed bounds are not yet reached from proved cells"""
import csv, missing as M
for r in csv.DictReader(open('implications.csv')):
    a = [tuple(map(int, x.replace('(', '').replace(')<=', ';').split(';'))) for x in r['assumes'].split()]
    print((r['m'], r['n']), '<=', r['ex'], '| assumed', len(a), '| not yet proved:', [(x, y, v) for x, y, v in a if M.V[x, y] > v] or 'NONE')

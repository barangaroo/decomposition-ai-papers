# Graphs with 63 and 64 vertices, one for each pair of part sizes

`graphs.json` holds 15 bipartite graphs as edge lists: 112 edges on 63 vertices and 115 on 64 (girth at least 8), 90 on 63 and 92 on 64 (girth at least 10).
They are the work of N. Afzaly and B. D. McKay: each is the first graph with its part sizes in their files `b46_n63e112`, `b46_n64e115`, `b468_n63e90` and `b468_n64e92`
(the full names, with the ending `.maybe.s6` that marks numbers of edges not proved largest there, are in `source_file`)
at https://users.cecs.anu.edu.au/~bdm/data/extremal.html, read on 24 December 2026. `source_file` and `number_in_file` give the place of each graph.
`replay/order63.py` checks the edge count, the part sizes and the girth of every graph with its own code.

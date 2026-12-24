/* Enumerate all fixed animals with at most maxn cells (Redelmeier's method) on the square
 * grid (d = 4) or the hexagonal grid (d = 6, neighbours of (x,y): (x+-1,y), (x,y+-1),
 * (x+1,y-1), (x-1,y+1)), and print the coordinates of every animal whose site perimeter
 * equals the known minimum p(n) + d/2. Abort if any animal has a smaller site perimeter.
 *
 * Usage: minimizers d maxn job workers
 * Output lines:  "A n x1 y1 ... xn yn"  (one minimizer, coordinates relative to the root cell)
 *                "T n count"            (number of animals with n cells in this job's share)
 * The search is split at depth 6 between `workers` jobs; job 0 also counts sizes below 6.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N 16
#define STRIDE 43
#define SIZE (40 * STRIDE)
#define ROOT (2 * STRIDE + 19)

static int maxn, dirs, job, workers, frame;
static int frontier[N + 1][6 * N], cover[SIZE], path[N], target[N + 1];
static char forbidden[SIZE];
static uint64_t total[N + 1];
static const int step[6] = {-STRIDE, -1, 1, STRIDE, STRIDE - 1, 1 - STRIDE};

static void fail(const char *msg) { fprintf(stderr, "%s\n", msg); exit(3); }

static void expand(int depth, int index, int pending, int covered) {
    if (depth == 6 && frame++ % workers != job) return;
    if (forbidden[index] || index < ROOT || index >= SIZE - STRIDE - 1) fail("boundary");
    int *row = frontier[depth];
    if (depth > 1) memcpy(row, frontier[depth - 1], sizeof(int) * (size_t)pending);
    path[depth - 1] = index;
    covered += cover[index]++ == 0;
    forbidden[index] = 1;
    for (int k = 0; k < dirs; k++) {
        int v = index + step[k];
        if (!cover[v]++) {
            ++covered;
            if (v > ROOT && !forbidden[v]) row[pending++] = v;
        }
    }
    if (depth >= 6 || job == 0) {
        ++total[depth];
        if (covered - depth < target[depth]) fail("smaller perimeter");
        if (covered - depth == target[depth]) {
            printf("A %d", depth);
            for (int i = 0; i < depth; i++)
                printf(" %d %d", path[i] % STRIDE - ROOT % STRIDE, path[i] / STRIDE - ROOT / STRIDE);
            printf("\n");
        }
    }
    int initial = pending;
    if (depth < maxn)
        while (pending) {
            int v = row[--pending];
            expand(depth + 1, v, pending, covered);
            forbidden[v] = 1;
        }
    for (int i = pending; i < initial; i++) forbidden[row[i]] = 0;
    forbidden[index] = 0;
    --cover[index];
    for (int k = 0; k < dirs; k++) --cover[index + step[k]];
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    dirs = atoi(argv[1]); maxn = atoi(argv[2]); job = atoi(argv[3]); workers = atoi(argv[4]);
    if ((dirs != 4 && dirs != 6) || maxn < 6 || maxn > N || workers < 1 || job < 0 || job >= workers) return 2;
    for (int n = 1; n <= maxn; n++) {
        int h = dirs == 6 ? 12 * n - 3 : 8 * n - 4, p = 0;
        while (p * p < h) ++p;
        target[n] = p + dirs / 2;
    }
    expand(1, ROOT, 0, 0);
    for (int i = 1; i <= maxn; i++) printf("T %d %llu\n", i, (unsigned long long)total[i]);
    return 0;
}

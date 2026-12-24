/* Exact spherical hole area bound for rational configurations in R^5. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define DIM 5
#define CHART_DIM 4
#define CORNERS (1 << CHART_DIM)
#define MAX_ROWS 30
#define GRID (INT64_C(1) << 20)
#define DENSITY_SCALE UINT64_C(1024)
#define RADIAL_SCALE INT64_C(10000)

typedef __int128 wide;

typedef struct {
    int64_t lo[CHART_DIM];
    int64_t hi[CHART_DIM];
} Box;

typedef struct {
    int64_t base;
    int64_t row[CHART_DIM];
    unsigned minimizing_corner;
} ChartRay;

typedef struct {
    ChartRay rays[MAX_ROWS];
    int ray_count;
    int depth_limit;
    int64_t scale_squared;
    int64_t threshold_num;
    int64_t threshold_den;
    uint64_t covered_weight;
    uint64_t suspect_weight;
    uint64_t suspect_density_weight;
    uint64_t visited_boxes;
} Chart;

static int covered(const Chart *chart, int64_t dot, int64_t norm)
{
    return dot > 0 && (wide)chart->threshold_den * dot * dot
                         > (wide)chart->threshold_num * chart->scale_squared * norm;
}

static int64_t squared_norm(const int64_t coord[CHART_DIM])
{
    int64_t result = GRID * GRID;
    for (int i = 0; i < CHART_DIM; ++i)
        result += coord[i] * coord[i];
    return result;
}

static int whole_box_covered(const Chart *chart, const Box *box)
{
    int64_t center[CHART_DIM];
    for (int i = 0; i < CHART_DIM; ++i)
        center[i] = (box->lo[i] + box->hi[i]) / 2;
    int64_t center_norm = squared_norm(center);

    int64_t corners[CORNERS][CHART_DIM];
    int64_t corner_norms[CORNERS];
    int corners_prepared = 0;
    for (int r = 0; r < chart->ray_count; ++r) {
        const ChartRay *ray = &chart->rays[r];
        int64_t dot = ray->base;
        for (int i = 0; i < CHART_DIM; ++i)
            dot += ray->row[i] * center[i];
        if (!covered(chart, dot, center_norm))
            continue;

        if (!corners_prepared) {
            for (unsigned corner = 0; corner < CORNERS; ++corner) {
                for (int i = 0; i < CHART_DIM; ++i)
                    corners[corner][i] = (corner & (1u << i)) ? box->hi[i] : box->lo[i];
                corner_norms[corner] = squared_norm(corners[corner]);
            }
            corners_prepared = 1;
        }

        unsigned count;
        for (count = 0; count < CORNERS; ++count) {
            unsigned corner = count ^ ray->minimizing_corner;
            dot = ray->base;
            for (int i = 0; i < CHART_DIM; ++i)
                dot += ray->row[i] * corners[corner][i];
            if (!covered(chart, dot, corner_norms[corner]))
                break;
        }
        if (count == CORNERS)
            return 1;
    }
    return 0;
}

static uint64_t density_upper(const Box *box)
{
    int64_t norm = GRID * GRID;
    for (int i = 0; i < CHART_DIM; ++i) {
        const int64_t closest = box->lo[i] > 0 ? box->lo[i] :
                                box->hi[i] < 0 ? box->hi[i] : 0;
        norm += closest * closest;
    }
    const uint64_t radial = (uint64_t)(RADIAL_SCALE * norm / (GRID * GRID));
    // For 1 <= z <= 5, sqrt(z) >= 1 + (z-1)/4.
    // Thus z^(-5/2) <= 4 / (z^2 * (3+z)).
    const uint64_t denominator = radial * radial * (3 * RADIAL_SCALE + radial);
    const uint64_t numerator = 4 * DENSITY_SCALE * RADIAL_SCALE * RADIAL_SCALE * RADIAL_SCALE;
    return (numerator + denominator - 1) / denominator;
}

static void split_cover(Chart *chart, Box box, int depth)
{
    const uint64_t weight = UINT64_C(1) << (chart->depth_limit - depth);
    chart->visited_boxes += 1;
    if (whole_box_covered(chart, &box)) {
        chart->covered_weight += weight;
        return;
    }
    if (depth == chart->depth_limit) {
        chart->suspect_weight += weight;
        chart->suspect_density_weight += density_upper(&box) * weight;
        return;
    }

    const int axis = depth % CHART_DIM;
    const int64_t mid = (box.lo[axis] + box.hi[axis]) / 2;
    const int64_t upper = box.hi[axis];
    box.hi[axis] = mid;
    split_cover(chart, box, depth + 1);
    box.lo[axis] = mid;
    box.hi[axis] = upper;
    split_cover(chart, box, depth + 1);
}

static int read_rows(const char *path, int antipodal, int64_t rows[MAX_ROWS][DIM], int64_t *scale)
{
    FILE *input = fopen(path, "r");
    if (input == NULL)
        return -1;
    if (fscanf(input, "%" SCNd64, scale) != 1 || *scale < 1 || *scale > 1000000) {
        fclose(input);
        return -1;
    }

    int source_limit = antipodal ? MAX_ROWS / 2 : MAX_ROWS;
    int count = 0;
    int64_t first;
    int parsed;
    while ((parsed = fscanf(input, "%" SCNd64, &first)) == 1) {
        if (count >= source_limit) {
            fclose(input);
            return -1;
        }
        rows[count][0] = first;
        for (int i = 1; i < DIM; ++i) {
            if (fscanf(input, "%" SCNd64, &rows[count][i]) != 1) {
                fclose(input);
                return -1;
            }
        }

        int64_t norm = 0;
        for (int i = 0; i < DIM; ++i) {
            const int64_t value = rows[count][i];
            if (value < -*scale || value > *scale) {
                fclose(input);
                return -1;
            }
            norm += value * value;
        }
        if (norm == 0 || norm > *scale * *scale) {
            fclose(input);
            return -1;
        }
        count += 1;
    }
    fclose(input);
    if (parsed != EOF || count == 0)
        return -1;

    if (antipodal) {
        for (int r = 0; r < count; ++r)
            for (int i = 0; i < DIM; ++i)
                rows[r + count][i] = -rows[r][i];
        count *= 2;
    }
    return count;
}

static Chart make_chart(int64_t rows[MAX_ROWS][DIM], int count, int64_t scale,
                        int fixed_axis, int sign, int depth, int64_t num, int64_t den)
{
    Chart chart = {0};
    chart.ray_count = count;
    chart.depth_limit = depth;
    chart.scale_squared = scale * scale;
    chart.threshold_num = num;
    chart.threshold_den = den;
    for (int r = 0; r < count; ++r) {
        ChartRay *ray = &chart.rays[r];
        ray->base = sign * GRID * rows[r][fixed_axis];
        int local = 0;
        for (int axis = 0; axis < DIM; ++axis) {
            if (axis == fixed_axis)
                continue;
            ray->row[local] = rows[r][axis];
            if (ray->row[local] < 0)
                ray->minimizing_corner |= 1u << local;
            local += 1;
        }
    }
    return chart;
}

int main(int argc, char **argv)
{
    if (argc < 4 || argc == 7 || argc > 8) {
        fputs("usage: certify_hole_s5 INPUT ANTIPODAL DEPTH [BUDGET_DENOMINATOR [weighted [RADIUS_NUM RADIUS_DEN]]]\n", stderr);
        return EXIT_FAILURE;
    }

    int antipodal = atoi(argv[2]);
    int depth = atoi(argv[3]);
    if ((antipodal != 0 && antipodal != 1) || depth < 1 || depth > 49) {
        fputs("invalid antipodal flag or depth\n", stderr);
        return EXIT_FAILURE;
    }

    const int64_t threshold_num = argc == 8 ? strtoll(argv[6], NULL, 10) : 2;
    const int64_t threshold_den = argc == 8 ? strtoll(argv[7], NULL, 10) : 5;
    if (threshold_num < 1 || threshold_num >= threshold_den || threshold_den > 1000000) {
        fputs("invalid threshold fraction\n", stderr);
        return EXIT_FAILURE;
    }
    int64_t rows[MAX_ROWS][DIM];
    int64_t scale;
    int count = read_rows(argv[1], antipodal, rows, &scale);
    if (count < 1) {
        fputs("invalid rows or scale\n", stderr);
        return EXIT_FAILURE;
    }

    uint64_t covered_weight = 0;
    uint64_t suspect_weight = 0;
    uint64_t suspect_density_weight = 0;
    uint64_t visited_boxes = 0;
    const int chart_multiplicity = antipodal ? 2 : 1;
    const Box root = {{-GRID, -GRID, -GRID, -GRID}, {GRID, GRID, GRID, GRID}};
    for (int axis = 0; axis < DIM; ++axis) {
        for (int sign = 1; sign >= (antipodal ? 1 : -1); sign -= 2) {
            Chart chart = make_chart(rows, count, scale, axis, sign, depth, threshold_num, threshold_den);
            split_cover(&chart, root, 0);
            if (chart.covered_weight + chart.suspect_weight != (UINT64_C(1) << depth)) {
                fputs("chart volume accounting failed\n", stderr);
                return EXIT_FAILURE;
            }
            covered_weight += chart.covered_weight * chart_multiplicity;
            suspect_weight += chart.suspect_weight * chart_multiplicity;
            suspect_density_weight += chart.suspect_density_weight * chart_multiplicity;
            visited_boxes += chart.visited_boxes;
        }
    }

    uint64_t root_weight = UINT64_C(1) << depth;
    printf("%d rays: %" PRIu64 " boxes visited, suspect volume = 16 * %" PRIu64
           "/%" PRIu64 ", covered weight = %" PRIu64 "\n",
           count, visited_boxes, suspect_weight, root_weight, covered_weight);
    printf("normalized Haar hole mass <= %" PRIu64 "/%" PRIu64 "\n",
           2 * suspect_weight, 3 * root_weight);
    printf("density-weighted Haar hole mass <= %" PRIu64 "/%" PRIu64 "\n",
           2 * suspect_density_weight, 3 * root_weight * DENSITY_SCALE);
    if (argc >= 5) {
        const int weighted = argc >= 6 && strcmp(argv[5], "weighted") == 0;
        if (argc >= 6 && !weighted) {
            fputs("invalid budget option\n", stderr);
            return EXIT_FAILURE;
        }
        const uint64_t weight = weighted ? suspect_density_weight : suspect_weight;
        const uint64_t denominator = weighted ? DENSITY_SCALE * root_weight : root_weight;
        uint64_t budget_denominator = strtoull(argv[4], NULL, 10);
        if (budget_denominator == 0 || budget_denominator > UINT64_C(1000000000) || (wide)2 * weight * budget_denominator >= (wide)3 * denominator) {
            fputs("hole mass budget failed\n", stderr);
            return EXIT_FAILURE;
        }
    }
    return EXIT_SUCCESS;
}

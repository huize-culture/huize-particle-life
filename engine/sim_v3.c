/*
 * 《粒子生命 · PARTICLE LIFE》V3 风格 A 视频号终极精剪版 — 满屏高密度实时物理引擎 (C99, -O3 + Spatial Grid)
 *
 * 新增升级：
 *   - Scene 1: 保留前 21.3s 满屏游动群落（23s–48s 铺垫已删除），直接干净黑场切入 Scene 2
 *   - Scene 2: 双团垂直居中于 y=0.84 (907px)，完美避开顶部放大矩阵与上移视频号字幕
 *   - Scene 3: 6色彩虹色带微调至 y=0.54..1.17 (583px..1263px)，上方留足空间给放大版 6×6 规则表
 *   - Scene 4A: 同一批 2,200 颗粒子现场连切 4 套截然不同的真实物理规则（零黑切，肉眼直击规律一变世界全变！）：
 *       stage 13 (规则 1/4): 发光细胞与包裹膜 (EX_CELLS)
 *       stage 14 (规则 2/4): 螺旋旋涡与迁徙鱼群 (EX_VORTEX)
 *       stage 15 (规则 3/4): 尾翼滑翔体与捕食生态 (EX_PREDATOR)
 *       stage 16 (规则 4/4): 律动晶格链条与多细胞网 (EX_LATTICE)
 *   - Scene 4B/C/D + Scene 5: 坍缩死块 → 冰冷星尘 → 混沌边缘醒来 → 宏大从容生命星海
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define N_MAX       2200
#define N_SPECIES   6
#define FPS         30
#define SUBSTEPS    3
#define WORLD_W     1.0
#define WORLD_H     1.77777778
#define HALF_W      0.5
#define HALF_H      0.88888889
#define PI          3.14159265358979323846

static uint64_t rng_state = 0x20261213DEADBEEFULL;
static double rand01(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return (double)((x * 2685821657736338717ULL) >> 11) * (1.0 / 9007199254740992.0);
}

static double wrap_x(double x) {
    while (x < 0.0) x += WORLD_W;
    while (x >= WORLD_W) x -= WORLD_W;
    return x;
}
static double wrap_y(double y) {
    while (y < 0.0) y += WORLD_H;
    while (y >= WORLD_H) y -= WORLD_H;
    return y;
}
static double min_dx(double dx) {
    if (dx > HALF_W) dx -= WORLD_W;
    else if (dx < -HALF_W) dx += WORLD_W;
    return dx;
}
static double min_dy(double dy) {
    if (dy > HALF_H) dy -= WORLD_H;
    else if (dy < -HALF_H) dy += WORLD_H;
    return dy;
}
static double clampd(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

#define MAX_CELLS 2048
static int head_cell[MAX_CELLS];
static int next_p[N_MAX];

typedef struct {
    double m[N_SPECIES][N_SPECIES];
    double r_max;
    double beta;
    double fscale;
    double half_life;
    double dt_scale;
} Params;

static double px[N_MAX], py[N_MAX], vx[N_MAX], vy[N_MAX];
static double ax[N_MAX], ay[N_MAX];
static uint8_t sp[N_MAX];

static void step_physics(int active_n, const Params *P, int toroidal, int substeps) {
    double r_max = P->r_max;
    double r_max2 = r_max * r_max;
    double inv_rmax = 1.0 / r_max;
    double beta = P->beta;
    double inv_beta = 1.0 / beta;
    double inv_1mb = 1.0 / (1.0 - beta);
    double dt = (P->dt_scale / (double)(FPS * substeps));
    double mu = pow(0.5, dt / P->half_life);
    double force_mul = P->fscale * r_max;

    int gx_n = (int)floor(WORLD_W / r_max);
    int gy_n = (int)floor(WORLD_H / r_max);
    if (gx_n < 3) gx_n = 3; if (gx_n > 24) gx_n = 24;
    if (gy_n < 3) gy_n = 3; if (gy_n > 42) gy_n = 42;
    int total_cells = gx_n * gy_n;
    double cw = WORLD_W / gx_n;
    double ch = WORLD_H / gy_n;

    for (int sub = 0; sub < substeps; sub++) {
        if (active_n <= 320) {
            for (int i = 0; i < active_n; i++) {
                double xi = px[i], yi = py[i];
                const double *row = P->m[sp[i]];
                double fxi = 0.0, fyi = 0.0;
                for (int j = 0; j < active_n; j++) {
                    if (i == j) continue;
                    double dx = toroidal ? min_dx(px[j] - xi) : (px[j] - xi);
                    double dy = toroidal ? min_dy(py[j] - yi) : (py[j] - yi);
                    double d2 = dx * dx + dy * dy;
                    if (d2 > 1e-10 && d2 < r_max2) {
                        double d = sqrt(d2);
                        double r = d * inv_rmax;
                        double fv = (r < beta) ? (r * inv_beta - 1.0)
                                               : (row[sp[j]] * (1.0 - fabs(2.0 * r - 1.0 - beta) * inv_1mb));
                        double id = fv / d;
                        fxi += dx * id;
                        fyi += dy * id;
                    }
                }
                ax[i] = fxi * force_mul;
                ay[i] = fyi * force_mul;
            }
        } else {
            for (int c = 0; c < total_cells; c++) head_cell[c] = -1;
            for (int i = 0; i < active_n; i++) {
                int cx = (int)(px[i] / cw); if (cx < 0) cx = 0; if (cx >= gx_n) cx = gx_n - 1;
                int cy = (int)(py[i] / ch); if (cy < 0) cy = 0; if (cy >= gy_n) cy = gy_n - 1;
                int cid = cy * gx_n + cx;
                next_p[i] = head_cell[cid];
                head_cell[cid] = i;
            }
            for (int i = 0; i < active_n; i++) {
                double xi = px[i], yi = py[i];
                const double *row = P->m[sp[i]];
                int cx = (int)(xi / cw); if (cx < 0) cx = 0; if (cx >= gx_n) cx = gx_n - 1;
                int cy = (int)(yi / ch); if (cy < 0) cy = 0; if (cy >= gy_n) cy = gy_n - 1;
                double fxi = 0.0, fyi = 0.0;

                for (int oy = -1; oy <= 1; oy++) {
                    int ny = cy + oy;
                    if (toroidal) { if (ny < 0) ny += gy_n; else if (ny >= gy_n) ny -= gy_n; }
                    else if (ny < 0 || ny >= gy_n) continue;
                    int row_off = ny * gx_n;
                    for (int ox = -1; ox <= 1; ox++) {
                        int nx = cx + ox;
                        if (toroidal) { if (nx < 0) nx += gx_n; else if (nx >= gx_n) nx -= gx_n; }
                        else if (nx < 0 || nx >= gx_n) continue;
                        for (int j = head_cell[row_off + nx]; j != -1; j = next_p[j]) {
                            if (i == j) continue;
                            double dx = toroidal ? min_dx(px[j] - xi) : (px[j] - xi);
                            double dy = toroidal ? min_dy(py[j] - yi) : (py[j] - yi);
                            double d2 = dx * dx + dy * dy;
                            if (d2 > 1e-10 && d2 < r_max2) {
                                double d = sqrt(d2);
                                double r = d * inv_rmax;
                                double fv = (r < beta) ? (r * inv_beta - 1.0)
                                                       : (row[sp[j]] * (1.0 - fabs(2.0 * r - 1.0 - beta) * inv_1mb));
                                double id = fv / d;
                                fxi += dx * id;
                                fyi += dy * id;
                            }
                        }
                    }
                }
                ax[i] = fxi * force_mul;
                ay[i] = fyi * force_mul;
            }
        }

        for (int i = 0; i < active_n; i++) {
            vx[i] = vx[i] * mu + ax[i] * dt;
            vy[i] = vy[i] * mu + ay[i] * dt;
            double s2 = vx[i] * vx[i] + vy[i] * vy[i];
            if (s2 > 0.72 * 0.72) {
                double sc = 0.72 / sqrt(s2);
                vx[i] *= sc; vy[i] *= sc;
            }
            if (toroidal) {
                px[i] = wrap_x(px[i] + vx[i] * dt);
                py[i] = wrap_y(py[i] + vy[i] * dt);
            } else {
                px[i] += vx[i] * dt;
                py[i] += vy[i] * dt;
                if (px[i] < 0.08) { px[i] = 0.08; vx[i] = fabs(vx[i]) * 0.7; }
                if (px[i] > 0.92) { px[i] = 0.92; vx[i] = -fabs(vx[i]) * 0.7; }
                if (py[i] < 0.42) { py[i] = 0.42; vy[i] = fabs(vy[i]) * 0.7; }
                if (py[i] > 1.22) { py[i] = 1.22; vy[i] = -fabs(vy[i]) * 0.7; }
            }
        }
    }
}

static void init_random_full(int n) {
    for (int i = 0; i < n; i++) {
        sp[i] = (uint8_t)(i % N_SPECIES);
        px[i] = rand01() * WORLD_W;
        py[i] = rand01() * WORLD_H;
        vx[i] = 0.0; vy[i] = 0.0;
    }
}

static void init_two_clusters(double ox, double cx, double cy) {
    int half = 100;
    for (int i = 0; i < half; i++) {
        double rr = 0.105 * sqrt((i + 0.5) / half);
        double ang = i * 2.399963229728653;
        sp[i] = 1; // Orange
        px[i] = ox + rr * cos(ang);
        py[i] = cy + rr * sin(ang);
        vx[i] = 0.0; vy[i] = 0.0;
    }
    for (int i = 0; i < half; i++) {
        double rr = 0.105 * sqrt((i + 0.5) / half);
        double ang = i * 2.399963229728653;
        sp[half + i] = 4; // Cyan
        px[half + i] = cx + rr * cos(ang);
        py[half + i] = cy + rr * sin(ang);
        vx[half + i] = 0.0; vy[half + i] = 0.0;
    }
    for (int i = 200; i < N_MAX; i++) {
        sp[i] = (uint8_t)(i % N_SPECIES);
        px[i] = 0.5; py[i] = cy; vx[i] = 0; vy[i] = 0;
    }
}

static void init_rainbow_stripes(int n_active) {
    // Positioned cleanly below enlarged centered 6x6 matrix (y=580..1240px on 1080x1920!)
    int per_col = n_active / N_SPECIES;
    double band_h = 0.102;
    double y0 = 0.55;
    for (int c = 0; c < N_SPECIES; c++) {
        for (int k = 0; k < per_col; k++) {
            int idx = c * per_col + k;
            sp[idx] = (uint8_t)c;
            px[idx] = 0.08 + rand01() * 0.84;
            py[idx] = y0 + c * band_h + rand01() * (band_h * 0.88);
            vx[idx] = 0.0; vy[idx] = 0.0;
        }
    }
}

static void make_params(Params *P) {
    // 0: IMPRESS_A — Cold-open full-screen Tom Mohr asymmetric living creatures
    double mA[6][6] = {
        {  0.42,  0.86, -0.35, -0.15,  0.22, -0.42 },
        { -0.48,  0.40,  0.84, -0.30, -0.18,  0.25 },
        {  0.20, -0.45,  0.42,  0.85, -0.32, -0.15 },
        { -0.20,  0.18, -0.48,  0.40,  0.84, -0.34 },
        { -0.32, -0.18,  0.22, -0.46,  0.42,  0.86 },
        {  0.84, -0.34, -0.18,  0.24, -0.45,  0.40 }
    };
    memcpy(P[0].m, mA, sizeof(mA));
    P[0].r_max = 0.115; P[0].beta = 0.34; P[0].fscale = 1.45; P[0].half_life = 0.042; P[0].dt_scale = 1.0;

    // 1: Unused in cut version
    P[1] = P[0];

    // 2: DEMO_IDLE (Scene 2A open dotted discs)
    memset(&P[2], 0, sizeof(Params));
    P[2].m[1][1] = 0.16; P[2].m[4][4] = 0.16;
    P[2].r_max = 0.18; P[2].beta = 0.36; P[2].fscale = 0.25; P[2].half_life = 0.045; P[2].dt_scale = 0.80;

    // 3: DEMO_ATTRACT
    P[3] = P[2];
    P[3].m[1][1] = 0.30; P[3].m[4][4] = 0.30;
    P[3].m[1][4] = 0.45; P[3].m[4][1] = 0.45;
    P[3].r_max = 0.62; P[3].beta = 0.20; P[3].fscale = 0.52;

    // 4: DEMO_REPEL
    P[4] = P[2];
    P[4].m[1][1] = 0.36; P[4].m[4][4] = 0.36;
    P[4].m[1][4] = -0.42; P[4].m[4][1] = -0.42;
    P[4].r_max = 0.44; P[4].beta = 0.22; P[4].fscale = 0.50;

    // 5: DEMO_ASYM (Orange chases Cyan +0.95, Cyan flees Orange -0.82)
    P[5] = P[2];
    P[5].m[1][1] = 0.44; P[5].m[4][4] = 0.44;
    P[5].m[1][4] = 0.95;
    P[5].m[4][1] = -0.82;
    P[5].r_max = 0.82; P[5].beta = 0.18; P[5].fscale = 0.92; P[5].half_life = 0.055; P[5].dt_scale = 1.0;

    // 6: SNAKE_BUILD (Scene 3 rainbow serpents)
    double mS[6][6] = {
        {  0.54,  0.88, -0.15, -0.30, -0.30, -0.22 },
        { -0.22,  0.54,  0.88, -0.15, -0.30, -0.30 },
        { -0.30, -0.22,  0.54,  0.88, -0.15, -0.30 },
        { -0.30, -0.30, -0.22,  0.54,  0.88, -0.15 },
        { -0.15, -0.30, -0.30, -0.22,  0.54,  0.88 },
        {  0.88, -0.15, -0.30, -0.30, -0.22,  0.54 }
    };
    memcpy(P[6].m, mS, sizeof(mS));
    P[6].r_max = 0.122; P[6].beta = 0.32; P[6].fscale = 1.42; P[6].half_life = 0.048; P[6].dt_scale = 1.0;

    // 7: ALIEN_ECO (Scene 4 intro & 4D Razor's edge)
    double mE[6][6] = {
        {  0.72,  0.46, -0.38, -0.45,  0.34, -0.22 },
        {  0.54, -0.26,  0.30, -0.28, -0.20,  0.42 },
        { -0.26,  0.34,  0.35,  0.90, -0.42,  0.18 },
        { -0.34, -0.22, -0.78,  0.38,  0.48, -0.30 },
        {  0.42, -0.18,  0.28, -0.40,  0.32,  0.80 },
        { -0.20,  0.46, -0.28,  0.32, -0.62,  0.12 }
    };
    memcpy(P[7].m, mE, sizeof(mE));
    P[7].r_max = 0.115; P[7].beta = 0.34; P[7].fscale = 1.48; P[7].half_life = 0.044; P[7].dt_scale = 1.0;

    // 8: COLLAPSE (gravity too strong -> dead frozen lumps)
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) P[8].m[i][j] = 0.96;
    P[8].r_max = 0.22; P[8].beta = 0.14; P[8].fscale = 2.20; P[8].half_life = 0.030; P[8].dt_scale = 1.0;

    // 9: DISPERSE (repulsion too strong -> cold isolated stardust)
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) P[9].m[i][j] = -0.96;
    P[9].r_max = 0.105; P[9].beta = 0.48; P[9].fscale = 2.10; P[9].half_life = 0.040; P[9].dt_scale = 1.0;

    // 10: CONTEMPLATION (Scene 5 serene breathing cosmos)
    double mC[6][6] = {
        {  0.62,  0.54, -0.26, -0.38,  0.28, -0.14 },
        {  0.56, -0.24,  0.48, -0.22, -0.18,  0.36 },
        { -0.24,  0.46,  0.28,  0.64, -0.32,  0.22 },
        { -0.34, -0.18, -0.46,  0.34,  0.58, -0.24 },
        {  0.24, -0.18,  0.36, -0.32,  0.30,  0.62 },
        { -0.14,  0.38,  0.22,  0.30, -0.42, -0.16 }
    };
    memcpy(P[10].m, mC, sizeof(mC));
    P[10].r_max = 0.122; P[10].beta = 0.34; P[10].fscale = 0.92; P[10].half_life = 0.048; P[10].dt_scale = 0.72;

    // ==================== 4 NEW LIVE RULE-FLIP EXAMPLES (Scene 4A Showcase) ====================
    // 11: EX_CELLS (规则 1/4 · 发光细胞与薄膜: concentric glowing proto-cells with outer membranes!)
    double mEx1[6][6] = {
        {  0.94,  0.35, -0.65, -0.75, -0.55, -0.45 },
        {  0.90, -0.42,  0.32, -0.55, -0.45, -0.35 },
        { -0.60,  0.72, -0.32, -0.42, -0.35, -0.25 },
        { -0.75, -0.55, -0.42,  0.94,  0.35, -0.65 },
        { -0.55, -0.45, -0.35,  0.90, -0.42,  0.32 },
        { -0.45, -0.35, -0.25, -0.60,  0.72, -0.32 }
    };
    memcpy(P[11].m, mEx1, sizeof(mEx1));
    P[11].r_max = 0.132; P[11].beta = 0.34; P[11].fscale = 1.65; P[11].half_life = 0.038; P[11].dt_scale = 1.0;

    // 12: EX_VORTEX (规则 2/4 · 旋涡与迁徙鱼群: sweeping turbulent cyclones & migrating flocks!)
    double mEx2[6][6] = {
        {  0.24,  0.95,  0.42, -0.25, -0.55, -0.88 },
        { -0.88,  0.24,  0.95,  0.42, -0.25, -0.55 },
        { -0.55, -0.88,  0.24,  0.95,  0.42, -0.25 },
        { -0.25, -0.55, -0.88,  0.24,  0.95,  0.42 },
        {  0.42, -0.25, -0.55, -0.88,  0.24,  0.95 },
        {  0.95,  0.42, -0.25, -0.55, -0.88,  0.24 }
    };
    memcpy(P[12].m, mEx2, sizeof(mEx2));
    P[12].r_max = 0.155; P[12].beta = 0.26; P[12].fscale = 1.72; P[12].half_life = 0.062; P[12].dt_scale = 1.0;

    // 13: EX_PREDATOR (规则 3/4 · 滑翔体与捕食生态: winged arrowheads & pack hunters chasing prey!)
    double mEx3[6][6] = {
        {  0.65,  0.92, -0.40,  0.86, -0.20, -0.55 },
        { -0.78,  0.55,  0.88, -0.35,  0.40, -0.30 },
        {  0.82, -0.68,  0.45, -0.30, -0.45,  0.50 },
        { -0.92, -0.55,  0.30,  0.72,  0.85, -0.62 },
        { -0.60, -0.40,  0.45, -0.72,  0.58,  0.90 },
        {  0.45, -0.35, -0.50,  0.75, -0.78,  0.48 }
    };
    memcpy(P[13].m, mEx3, sizeof(mEx3));
    P[13].r_max = 0.125; P[13].beta = 0.30; P[13].fscale = 1.75; P[13].half_life = 0.048; P[13].dt_scale = 1.0;

    // 14: EX_LATTICE (规则 4/4 · 律动晶格链条: living geometric webs & pulsing DNA-like chains!)
    double mEx4[6][6] = {
        { -0.42,  0.92, -0.58,  0.18, -0.58,  0.76 },
        {  0.76, -0.42,  0.92, -0.58,  0.18, -0.58 },
        { -0.58,  0.76, -0.42,  0.92, -0.58,  0.18 },
        {  0.18, -0.58,  0.76, -0.42,  0.92, -0.58 },
        { -0.58,  0.18, -0.58,  0.76, -0.42,  0.92 },
        {  0.92, -0.58,  0.18, -0.58,  0.76, -0.42 }
    };
    memcpy(P[14].m, mEx4, sizeof(mEx4));
    P[14].r_max = 0.122; P[14].beta = 0.43; P[14].fscale = 1.55; P[14].half_life = 0.036; P[14].dt_scale = 1.0;
}

int main(int argc, char **argv) {
    if (argc < 18) {
        fprintf(stderr, "Usage: %s out.bin total_dur s2_intro s2_force s2_repel s2_asym s3_setup s3_go s4_ecosys s4_ex1 s4_ex2 s4_ex3 s4_ex4 s4_collapse s4_disperse s4_edge s5_doubt\n", argv[0]);
        return 1;
    }
    const char *out_path = argv[1];
    double total_dur   = atof(argv[2]);
    double s2_intro    = atof(argv[3]);
    double s2_force    = atof(argv[4]);
    double s2_repel    = atof(argv[5]);
    double s2_asym     = atof(argv[6]);
    double s3_setup    = atof(argv[7]);
    double s3_go       = atof(argv[8]);
    double s4_ecosys   = atof(argv[9]);
    double s4_ex1      = atof(argv[10]);
    double s4_ex2      = atof(argv[11]);
    double s4_ex3      = atof(argv[12]);
    double s4_ex4      = atof(argv[13]);
    double s4_collapse = atof(argv[14]);
    double s4_disperse = atof(argv[15]);
    double s4_edge     = atof(argv[16]);
    double s5_doubt    = atof(argv[17]);

    uint32_t num_frames = (uint32_t)llround(total_dur * FPS);
    printf("Simulating V3 WeChat-Channels Ultimate N=%d across %u frames (%.2fs @ %dfps)...\n", N_MAX, num_frames, total_dur, FPS);

    Params P[15];
    make_params(P);

    float *meta_buf = (float *)malloc((size_t)num_frames * 44 * sizeof(float));
    uint8_t *sp_buf = (uint8_t *)malloc((size_t)num_frames * N_MAX * sizeof(uint8_t));
    uint16_t *pos_buf = (uint16_t *)malloc((size_t)num_frames * N_MAX * 2 * sizeof(uint16_t));
    if (!meta_buf || !sp_buf || !pos_buf) { fprintf(stderr, "OOM\n"); return 1; }

    // Pre-warm Scene 1A (340 physics frames BEFORE frame 0)
    init_random_full(N_MAX);
    for (int w = 0; w < 340; w++) step_physics(N_MAX, &P[0], 1, SUBSTEPS);

    int cur_stage = -1;
    int active_n = N_MAX;

    for (uint32_t f = 0; f < num_frames; f++) {
        double t = (double)f / (double)FPS;
        int stage = 0;
        if (t < s2_intro) stage = 0;         // 1A: Cold-open living gliders/chasers
        else if (t < s2_force) stage = 2;    // 2A: Clean 2-cluster idle + 位置/速度/颜色
        else if (t < s2_repel) stage = 3;    // 2B: Mutual attract
        else if (t < s2_asym) stage = 4;     // 2B2: Mutual repel + big 2x2 matrix
        else if (t < s3_setup) stage = 5;    // 2C: Broken symmetry rocket chase!
        else if (t < s3_go) stage = 6;       // 3A: 6 rainbow bands lined up static
        else if (t < s4_ecosys) stage = 7;   // 3B: Snakes released!
        else if (t < s4_ex1) stage = 8;      // 4A0: 2200-particle alien ecosystem intro
        else if (t < s4_ex2) stage = 13;     // 4A1: 规则 1/4 · 发光细胞与薄膜 (EX_CELLS, LIVE FLIP!)
        else if (t < s4_ex3) stage = 14;     // 4A2: 规则 2/4 · 旋涡与迁徙群 (EX_VORTEX, LIVE FLIP!)
        else if (t < s4_ex4) stage = 15;     // 4A3: 规则 3/4 · 滑翔体与捕食生态 (EX_PREDATOR, LIVE FLIP!)
        else if (t < s4_collapse) stage = 16;// 4A4: 规则 4/4 · 律动晶格链条 (EX_LATTICE, LIVE FLIP!)
        else if (t < s4_disperse) stage = 9; // 4B: Gravity collapse
        else if (t < s4_edge) stage = 10;    // 4C: Cold dispersal
        else if (t < s5_doubt) stage = 11;   // 4D: Razor's edge reawakening
        else stage = 12;                     // 5: Contemplation cosmos

        if (stage != cur_stage) {
            if (stage == 2) {
                init_two_clusters(0.30, 0.70, 0.84);
                active_n = 200;
            } else if (stage == 5) {
                init_two_clusters(0.34, 0.58, 0.84);
                for (int i = 0; i < 200; i++) { vy[i] = (sp[i] == 4) ? -0.12 : 0.04; }
                active_n = 200;
            } else if (stage == 6) {
                init_rainbow_stripes(1800);
                active_n = 1800;
            } else if (stage == 8) {
                init_random_full(N_MAX);
                for (int w = 0; w < 160; w++) step_physics(N_MAX, &P[7], 1, SUBSTEPS);
                active_n = N_MAX;
            } else if (stage == 13 || stage == 14 || stage == 15 || stage == 16) {
                // LIVE IN-PLACE RULE FLIP! Keep the EXACT same particles, just give a tiny thermal nudge
                // so the new matrix breaks previous equilibria instantaneously right before the viewer's eyes!
                for (int i = 0; i < active_n; i++) {
                    vx[i] = vx[i] * 0.35 + (rand01() - 0.5) * 0.08;
                    vy[i] = vy[i] * 0.35 + (rand01() - 0.5) * 0.08;
                }
            }
            cur_stage = stage;
        }

        const Params *useP = &P[0];
        int tor = 1;
        if (stage == 0) { useP = &P[0]; }
        else if (stage == 2) { useP = &P[2]; tor = 0; }
        else if (stage == 3) { useP = &P[3]; tor = 0; }
        else if (stage == 4) { useP = &P[4]; tor = 0; }
        else if (stage == 5) { useP = &P[5]; tor = 1; }
        else if (stage == 6) {
            useP = &P[6];
            for (int i = 0; i < active_n; i++) {
                px[i] = clampd(px[i] + (rand01() - 0.5) * 0.0005, 0.08, 0.92);
                py[i] = clampd(py[i] + (rand01() - 0.5) * 0.0005, 0.55, 1.18);
            }
        }
        else if (stage == 7) {
            Params ps = P[6];
            if (t > s3_go + 14.0) ps.dt_scale = 0.45;
            step_physics(active_n, &ps, 1, SUBSTEPS);
            useP = &P[6];
        }
        else if (stage == 8)  { useP = &P[7]; }
        else if (stage == 13) { useP = &P[11]; }
        else if (stage == 14) { useP = &P[12]; }
        else if (stage == 15) { useP = &P[13]; }
        else if (stage == 16) { useP = &P[14]; }
        else if (stage == 9)  { useP = &P[8]; }
        else if (stage == 10) {
            for (int i = 0; i < active_n; i++) {
                vx[i] += (rand01() - 0.5) * 0.045;
                vy[i] += (rand01() - 0.5) * 0.045;
            }
            useP = &P[9];
        }
        else if (stage == 11) { useP = &P[7]; }
        else { useP = &P[10]; }

        if (stage != 6 && stage != 7) {
            step_physics(active_n, useP, tor, SUBSTEPS);
        }

        double sum_spd = 0.0, ocx = 0, ocy = 0, ccx = 0, ccy = 0;
        int on = 0, cn = 0;
        for (int i = 0; i < active_n; i++) {
            sum_spd += sqrt(vx[i] * vx[i] + vy[i] * vy[i]);
            if (stage >= 2 && stage <= 5) {
                if (sp[i] == 1) { ocx += px[i]; ocy += py[i]; on++; }
                else if (sp[i] == 4) { ccx += px[i]; ccy += py[i]; cn++; }
            }
        }

        float *mp = meta_buf + (size_t)f * 44;
        for (int r = 0; r < 6; r++)
            for (int c = 0; c < 6; c++)
                mp[r * 6 + c] = (float)useP->m[r][c];
        mp[36] = (float)active_n;
        mp[37] = (float)stage;
        mp[38] = (float)(sum_spd / active_n);
        mp[39] = (float)useP->r_max;
        mp[40] = on ? (float)(ocx / on) : 0.3f;
        mp[41] = on ? (float)(ocy / on) : 0.84f;
        mp[42] = cn ? (float)(ccx / cn) : 0.7f;
        mp[43] = cn ? (float)(ccy / cn) : 0.84f;

        uint8_t *spp = sp_buf + (size_t)f * N_MAX;
        memcpy(spp, sp, N_MAX);

        uint16_t *pp = pos_buf + (size_t)f * N_MAX * 2;
        for (int i = 0; i < N_MAX; i++) {
            pp[i * 2]     = (uint16_t)llround(clampd(px[i] / WORLD_W, 0.0, 1.0) * 65535.0);
            pp[i * 2 + 1] = (uint16_t)llround(clampd(py[i] / WORLD_H, 0.0, 1.0) * 65535.0);
        }

        if ((f + 1) % 1500 == 0 || f == num_frames - 1) {
            printf("  Frame %u/%u (t=%.1fs) | stage=%d | activeN=%d | avgSpd=%.3f\n",
                   f + 1, num_frames, t, stage, active_n, mp[38]);
            fflush(stdout);
        }
    }

    FILE *fp = fopen(out_path, "wb");
    if (!fp) return 1;
    uint32_t hdr[4] = { N_MAX, num_frames, FPS, N_SPECIES };
    fwrite(hdr, sizeof(uint32_t), 4, fp);
    fwrite(meta_buf, sizeof(float), (size_t)num_frames * 44, fp);
    fwrite(sp_buf, sizeof(uint8_t), (size_t)num_frames * N_MAX, fp);
    fwrite(pos_buf, sizeof(uint16_t), (size_t)num_frames * N_MAX * 2, fp);
    fclose(fp);
    free(meta_buf); free(sp_buf); free(pos_buf);
    printf("Wrote V3 toroidal simulation -> %s\n", out_path);
    return 0;
}

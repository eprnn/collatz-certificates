/* Referee literal replay of Lemma pads(3): L W B^k S_j R ->*_H L W S_{j+k} R.
 * Reads the middle word (letters f t 0 1 2) of the region B^k S_j from a file; the prefix L W and the
 * end marker R are implicit and never touched. Every step is one application of one of the eleven rules
 * of H to adjacent letters (table below), counted per rule. Strategy: (1) carry every trit left across the
 * bits (leftmost trit first); (2) at R fire ffR->0R or tttR->22R when the last letters match, then carry the
 * emitted trit(s) left; stop when no bit is left, fail if neither dynamic rule matches.
 * Output: counts per rule, the dynamic history (a = ffR->0R, b = tttR->22R), the final middle word. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *CL[6] = {"f0", "f1", "f2", "t0", "t1", "t2"};
static const char *CR[6] = {"0f", "0t", "1f", "1t", "2f", "2t"};
static unsigned long long cnt[6], n_ff, n_ttt;

static inline void carry(char *a, long i) { /* rewrite a[i-1]a[i] by the matching carry rule */
    int r;
    for (r = 0; r < 6; r++) if (a[i - 1] == CL[r][0] && a[i] == CL[r][1]) break;
    if (r == 6) { fprintf(stderr, "no carry redex at %ld: %c%c\n", i, a[i - 1], a[i]); exit(2); }
    a[i - 1] = CR[r][0]; a[i] = CR[r][1]; cnt[r]++;
}

int main(int argc, char **argv) {
    if (argc < 4) return 1;
    FILE *fi = fopen(argv[1], "r"); if (!fi) return 1;
    fseek(fi, 0, SEEK_END); long n = ftell(fi); fseek(fi, 0, SEEK_SET);
    char *a = malloc(n + 8); if (fread(a, 1, n, fi) != (size_t)n) return 1; fclose(fi);
    while (n > 0 && (a[n - 1] == '\n' || a[n - 1] == ' ')) n--;
    long nt = 0;                      /* a[0..nt) = trits already carried to the left */
    /* phase 1: sort the initial trits to the left */
    for (long p = 0; p < n; p++) {
        if (a[p] == '0' || a[p] == '1' || a[p] == '2') {
            for (long i = p; i > nt; i--) carry(a, i);
            nt++;
        }
    }
    char *hist = malloc(n + 8); long nh = 0;
    /* phase 2: dynamic rules at R */
    for (;;) {
        long nb = n - nt;
        if (nb == 0) break;
        if (nb >= 2 && a[n - 1] == 'f' && a[n - 2] == 'f') {          /* ffR -> 0R */
            a[n - 2] = '0'; n -= 1; n_ff++; hist[nh++] = 'a';
            for (long i = n - 1; i > nt; i--) carry(a, i);
            nt++;
        } else if (nb >= 3 && a[n - 1] == 't' && a[n - 2] == 't' && a[n - 3] == 't') { /* tttR -> 22R */
            a[n - 3] = '2'; a[n - 2] = '2'; n -= 1; n_ttt++; hist[nh++] = 'b';
            for (long i = n - 2; i > nt; i--) carry(a, i);
            nt++;
            for (long i = n - 1; i > nt; i--) carry(a, i);
            nt++;
        } else {
            fprintf(stderr, "STUCK with %ld bits left, tail %c%c%c\n", nb, nb >= 3 ? a[n - 3] : '-', nb >= 2 ? a[n - 2] : '-', a[n - 1]);
            printf("stuck 1\n"); return 3;
        }
    }
    hist[nh] = 0; a[n] = 0;
    FILE *fo = fopen(argv[2], "w"); fwrite(a, 1, n, fo); fclose(fo);
    fo = fopen(argv[3], "w"); fwrite(hist, 1, nh, fo); fclose(fo);
    unsigned long long tot = 0;
    for (int r = 0; r < 6; r++) { printf("%s->%s %llu\n", CL[r], CR[r], cnt[r]); tot += cnt[r]; }
    printf("ffR->0R %llu\ntttR->22R %llu\ncarries %llu\nleft 0\nfinal_len %ld\n", n_ff, n_ttt, tot, n);
    return 0;
}

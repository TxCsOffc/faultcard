#include <stdio.h>

int sum_wrong(int *a, int n) {
    int s = 0;
    for (int i = 0; i <= n; i++) {
        s += a[i];
    }
    return s;
}

int main(void) {
    int pcs[] = {4, 16, 8, 32, 2};
    printf("%d\n", sum_wrong(pcs, 5));
    return 0;
}

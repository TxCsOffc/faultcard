#include <cstdio>
#include <climits>
int add(int a, int b) { return a + b; }
int main(int c, char**) {
    int *p = new int(100); delete p; int x = *p;
    printf("%d %d\n", x, add(INT_MAX, c));
}

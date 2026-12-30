#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct node { int v; struct node *next; };
int main(int argc, char **argv) {
    int which = argc > 1 ? atoi(argv[1]) : 0;
    struct node *head = NULL;
    const char *name = "breakpoint";
    int zero = 0;
    if (which == 1) printf("%d\n", head->v);
    if (which == 2) printf("%d\n", 10 / zero);
    if (which == 3) { char *copy = malloc(strlen(name)); strcpy(copy, name); puts(copy); free(copy); }
    if (which == 4) { char *p = malloc(4); free(p); free(p); }
    if (which == 5) { int big = 2147483647; big += argc; printf("%d\n", big); }
    if (which == 6) { int a[3] = {1, 2, 3}; int i = -1; printf("%d\n", a[i]); }
    return 0;
}

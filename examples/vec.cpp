#include <cstdio>
#include <vector>
int main() {
    std::vector<int> pcs{4, 16, 8, 32, 2};
    int s = 0;
    for (size_t i = 0; i <= pcs.size(); i++) s += pcs[i];
    printf("%d\n", s);
}

#include <metal_stdlib>
using namespace metal;

//@ requires x >= 0
//@ ensures result >= 0 && result < 16
int tile_of(int x) {
    return (x * 65537 >> 4) & 15;
}

//@ requires n > 0
//@ ensures result >= 0
uint brightest(device const uint *lamps [[buffer(0)]], constant uint &n [[buffer(1)]]) {
    uint best = 0;
    for (uint i = 0; i < n; i++) {
        best = max(best, lamps[i]);
    }
    return best;
}

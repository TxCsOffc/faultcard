//@ requires *player >= 0 && *player <= 100
//@ ensures *player >= 0 && *player <= 100
void heal(int *player) {
    *player = *player + 25;
}

//@ requires *player >= 0 && *player <= 100 && hit >= 0
//@ ensures *player >= 0 && *player <= old(*player)
void damage(int *player, int hit) {
    *player = *player - hit;
    if (*player < 0) {
        *player = 0;
    }
}

//@ requires n >= 0
//@ ensures result >= 0 && result <= n
int count_weak(int *pcs, int n) {
    int weak = 0;
    for (int i = 0; i <= n; i++) {
        if (pcs[i] < 8) {
            weak++;
        }
    }
    return weak;
}

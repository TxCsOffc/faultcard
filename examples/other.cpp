#include <map>
#include <string>
#include <memory>
#include <stdexcept>
#include <cassert>
#include <cstdio>
struct Shape { virtual ~Shape() = default; virtual int area() const = 0; };
struct Box : Shape { int w; explicit Box(int w) : w(w) {} int area() const override { return w * w; } };
int main(int argc, char **) {
    if (argc == 2) { std::map<std::string, int> m; return m.at("missing"); }
    if (argc == 3) { std::unique_ptr<Shape> p; return p->area(); }
    if (argc == 4) { assert(argc < 4 && "too many"); }
    if (argc == 5) { throw std::runtime_error("no file"); }
    std::unique_ptr<Shape> p = std::make_unique<Box>(3);
    printf("%d\n", p->area());
}

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
static NSString *code = @"#include <metal_stdlib>\n"
"using namespace metal;\n"
"kernel void sum_wrong(device const int *a [[buffer(0)]], device int *out [[buffer(1)]], constant int &n [[buffer(2)]]) {\n"
"    int s = 0;\n"
"    for (int i = 0; i <= n; i++) {\n"
"        s += a[i];\n"
"    }\n"
"    out[0] = s;\n"
"}\n"
"kernel void overflow(device const int *a [[buffer(0)]], device int *out [[buffer(1)]], constant int &n [[buffer(2)]]) {\n"
"    int big = a[0] + 2147483640;\n"
"    out[0] = big + n;\n"
"}\n"
"kernel void not_a_number(device const int *a [[buffer(0)]], device float *out [[buffer(1)]], constant int &n [[buffer(2)]]) {\n"
"    out[0] = sqrt(float(a[0] - 100)) + 1.0f / float(n - 5);\n"
"}\n"
"kernel void forever_far(device const int *a [[buffer(0)]], device int *out [[buffer(1)]], constant int &n [[buffer(2)]]) {\n"
"    out[n * 100000] = 7;\n"
"}\n";
int main(int argc, char **argv) {
  @autoreleasepool {
    id<MTLDevice> d = MTLCreateSystemDefaultDevice();
    MTLCompileOptions *o = [MTLCompileOptions new];
    NSError *e = nil; if (argc < 2) return 2;
    id<MTLLibrary> lib = [d newLibraryWithSource:code options:o error:&e];
    if (!lib) { NSLog(@"%@", e); return 2; }
    id<MTLComputePipelineState> p = [d newComputePipelineStateWithFunction:[lib newFunctionWithName:@(argv[1])] error:&e];
    int a[] = {4, 16, 8, 32, 2}, n = 5;
    id<MTLBuffer> A = [d newBufferWithBytes:a length:sizeof a options:0], O = [d newBufferWithLength:4 options:0];
    A.label = @"pcs"; O.label = @"out";
    id<MTLCommandQueue> q = [d newCommandQueue];
    id<MTLCommandBuffer> c = [q commandBuffer];
    id<MTLComputeCommandEncoder> x = [c computeCommandEncoder];
    [x setComputePipelineState:p]; [x setBuffer:A offset:0 atIndex:0]; [x setBuffer:O offset:0 atIndex:1]; [x setBytes:&n length:4 atIndex:2];
    [x dispatchThreads:MTLSizeMake(1,1,1) threadsPerThreadgroup:MTLSizeMake(1,1,1)];
    [x endEncoding]; [c commit]; [c waitUntilCompleted];
    printf("int %d, float %f, status %lu %s\n", *(int *)O.contents, *(float *)O.contents, (unsigned long)c.status, c.error ? c.error.localizedDescription.UTF8String : "");
  }
}

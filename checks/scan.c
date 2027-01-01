/* Read-only access to the red samples of a JPEG with Apple's ImageIO.
   No drawing is changed or included in the verification bundle. */
#include <CoreFoundation/CoreFoundation.h>
#include <CoreGraphics/CoreGraphics.h>
#include <ImageIO/ImageIO.h>
#include <stdio.h>
#include <string.h>
int main(int argc, char **argv){
    if (argc != 2) return 1;
    CFURLRef u=CFURLCreateFromFileSystemRepresentation(NULL,(const UInt8 *)argv[1],strlen(argv[1]),0);
    CGImageSourceRef in=CGImageSourceCreateWithURL(u,NULL);
    if (!in) return 2;
    CGImageRef pic=CGImageSourceCreateImageAtIndex(in,0,NULL);
    if (!pic) return 3;
    size_t w=CGImageGetWidth(pic), h=CGImageGetHeight(pic);
    CGColorSpaceRef s=CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
    CGContextRef ctx=CGBitmapContextCreate(NULL,w,h,8,w*4,s,kCGImageAlphaNoneSkipLast|kCGBitmapByteOrder32Big);
    if (!ctx) return 4;
    CGContextDrawImage(ctx,CGRectMake(0,0,w,h),pic);
    unsigned char *p=CGBitmapContextGetData(ctx);
    printf("%zu %zu\n",w,h);
    for(size_t i=0;i<w*h;i++) putchar(p[4*i]);
    CGContextRelease(ctx);CGColorSpaceRelease(s);CGImageRelease(pic);CFRelease(in);CFRelease(u);
    return 0;
}

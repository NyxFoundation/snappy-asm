/* How long a copy takes for each distance between source and target modulo 4096. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static int cmp(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return (x>y)-(x<y);}
static void rep(void*d,const void*s,size_t n){__asm__ volatile("rep movsb":"+D"(d),"+S"(s),"+c"(n)::"memory");}
int main(void){ uint8_t*m=mmap(0,1<<20,3,MAP_PRIVATE|MAP_ANONYMOUS|MAP_POPULATE,-1,0); memset(m,1,1<<20);
 const size_t N[]={1200,2048,2112,4096,16384}; const int D[]={0,1,16,32,63,64,128,256,512,1024,2048,3072,4000,4064,4080};
 for(int kind=0;kind<2;kind++) for(int n=0;n<5;n++){ printf("%s %5zu:",kind?"rep movsb":"memcpy   ",N[n]); for(unsigned d=0;d<sizeof D/sizeof*D;d++){ double t[31]; uint8_t*s=m+4096+16,*o=m+(1<<19)+16+D[d]; for(int i=0;i<31;i++){double a=now();for(int k=0;k<50;k++){ if(kind)rep(o,s,N[n]); else memcpy(o,s,N[n]); __asm__ volatile(""::: "memory");}t[i]=(now()-a)/50;} qsort(t,31,8,cmp); printf(" %d=%.0f",D[d],t[15]);} puts("");} }

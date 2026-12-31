#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
extern uint64_t nyx_snappy_v1_copy_crc32c_clmul(uint64_t *);
static uint64_t now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1000000000ull+t.tv_nsec;}
static int cmp(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return (x>y)-(x<y);}
int main(void){
  enum{N=16680};
  uint8_t *m=mmap(0,1<<20,3,MAP_PRIVATE|MAP_ANONYMOUS|MAP_POPULATE,-1,0);
  for(int i=0;i<1<<20;i++)m[i]=i*7+(i>>8);
  static uint64_t c[32];
  const int srcs[]={0,8,1,57}; 
  for(int s=0;s<4;s++){ double worst=0,best=1e9; int wd=0; printf("src+%d:",srcs[s]);
    for(int d=0;d<4096;d+= (d<256||d>=3840)?16:128){ double t[15];
      uint8_t *in=m+4096+srcs[s],*out=m+(1<<19)+d;
      for(int r=0;r<15;r++){uint64_t a=now();for(int k=0;k<40;k++){c[10]=(uint64_t)in;c[11]=N;c[12]=(uint64_t)out;c[13]=N;nyx_snappy_v1_copy_crc32c_clmul(c);}t[r]=(now()-a)/40.0;}
      qsort(t,15,8,cmp); if(t[7]>worst){worst=t[7];wd=d;} if(t[7]<best)best=t[7]; if(d%256==0||d<64) printf(" %d=%.0f",d,t[7]);
    } printf("\n  best %.0f worst %.0f at %d\n",best,worst,wd);}
}

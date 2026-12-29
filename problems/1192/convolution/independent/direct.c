#include <stdlib.h>
#include <stdio.h>
#include <assert.h>
#include <string.h>
#define P 151
static int a[P*P*P], b[P*P*P], powers[P][P];
static int cube[P][3][3];
static int min(int x,int y){return x<y?x:y;}
static int max(int x,int y){return x>y?x:y;}
static int prime(int p){for(int i=2;i*i<=p;i++)if(p%i==0)return 0;return 1;}
static int fact(int n, int p){int r=1;for(int i=2;i<=n;i++)r=r*i%p;return r;}
static int pw(int x,int n,int p){int r=1;for(int i=0;i<n;i++)r=(r*x)%p;return (r+p)%p;}
static int inv(int x,int p){return pw(x,p-2,p);}
int main(){
 int primes=0,total=0,totalzero=0;
 for(int p=7;p<=P;p+=6)if(prime(p)){
  primes++;
  int N=p-1, n=p*p*p,r=0;
  memset(a,0,n*sizeof(int));
  for(int u=1;u<p;u++)if(u*u*u%p==1){
   for(int t=0;t<p;t++){
    int q=u;
    for(int d=0;d<3;d++)cube[t][r][d]=q=q*t%p;
   }r++;
  }assert(r==3);
  for(int i=0;i<p;i++)for(int j=0;j<p;j++)for(int k=0;k<p;k++){
   int idx=0;
   for(int d=0;d<3;d++)idx=idx*p+(cube[i][0][d]+cube[j][1][d]+cube[k][2][d])%p;
   a[idx]++;
  }
  for(int x=0;x<p;x++){
   powers[0][x]=1;
   for(int d=1;d<p;d++)powers[d][x]=powers[d-1][x]*x%p;
  }
  for(int idx=0;idx<n;idx++)a[idx]%=p;
  // Ordinary moments x^i y^j on z slices. Rotate slow axis into fast one.
  for(int d=0;d<2;d++){
   for(int jk=0;jk<p*p;jk++)for(int deg=0;deg<p;deg++){
    int s=0;for(int i=0;i<p;i++)s+=powers[deg][i]*a[i*p*p+jk];
    b[jk*p+deg]=s%p;
   }memcpy(a,b,n*sizeof(int));
  }
  int top=-1,empty=0;int val[3*P];for(int M=0;M<=3*N;M++)val[M]=100000;
  for(int i=0;i<p;i++)for(int j=0;j<p;j++){
   int v[P];for(int z=0;z<p;z++)v[z]=a[(z*p+i)*p+j];
   for(int M=0;M<=3*N;M++){
    int live=0;
    for(int z=0;z<p;z++)live|=v[z];
    if(!live)break;
    top=max(top,M);
    for(int l=0;l<p && i+j+l<val[M];l++){
     int s=0;
     for(int z=0;z<p;z++)s+=powers[l][z]*v[z];
     if(s%p){val[M]=i+j+l;break;}
    }
    int last=v[N];
    for(int z=N;z>0;z--)v[z]=(v[z-1]-v[z]+p)%p;
    v[0]=(last-v[0]+p)%p;
   }
  }
  for(int M=0;M<=3*N;M++){
   total++;
   int v=100000;
   if(p==7?M==0:M<=3*(N/4)){
    v=M+max(N+6*((M+11)/12),6*((M+2)/3));
    if(M>0){
     int m=(M+2)/3,B=(v-M)/6,g=N-4*B,al=3*(B-m),l=N-3*m;
     int i=l-3*g,j=N-2*al;
     int s=0;for(int z=0;z<p;z++)s+=powers[l][z]*a[(z*p+i)*p+j];
     int expect=(p-fact(l,p))*inv(fact(al,p)*fact(B,p)%p*fact(g,p)%p,p)%p*pw(3,al,p)%p*pw(-27,B,p)%p*pw(4,g,p)%p*inv(pw(4,l,p),p)%p;
     assert(expect && s%p==expect);
    }
   }else{empty++;totalzero++;}
   if(v!=val[M]){printf("Mismatch p %d M %d expected %d got %d\n",p,M,v,val[M]);return 1;}
  }
  printf("p=%3d last nonzero M=%3d checked=%3d zero=%3d vtop=%3d\n",p,top,3*N+1,empty,val[top]);fflush(stdout);
 }
 printf("primes=%d orders=%d zero=%d\n",primes,total,totalzero);return 0;
}

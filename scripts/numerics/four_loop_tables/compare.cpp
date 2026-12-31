// Last step only. Inputs are complete text tables, in source row order.
#include "exact.h"
int main(int argc,char**argv){
 bool ignore_kind=argc==7&&string(argv[6])=="--ignore-kind";
 if(argc!=6&&!ignore_kind)fail("compare OFFSET WIDTH ROWS RECOVERED REFERENCE [--ignore-kind]");
 int off=atoi(argv[1]),width=atoi(argv[2]),n=atoi(argv[3]);
 if(off<0||off>=width||width>WW||n<=0)fail("invalid dimensions");
 ifstream left(argv[4]),right(argv[5]);
 if(!left||!right)fail("open input");
 omp_set_num_threads(min(16,omp_get_max_threads()));
 long rowbad=0,mismatch=0,metadata=0,nonzero=0,relabelled=0;
 // The sector column is a label. The two tables may number the sectors
 // differently, but each sector of the first must have one name in the second.
 unordered_map<int,int> name;
 const int B=16384;vector<string>a(B),b(B);vector<int>sa(B),sb(B);double start=seconds();
 for(int base=0;base<n;base+=B){
  int count=min(n-base,B);
  for(int j=0;j<count;j++)if(!getline(left,a[j])||!getline(right,b[j]))fail("truncated at row %d",base+j);
  #pragma omp parallel reduction(+:rowbad,mismatch,metadata,nonzero)
  {
   Line x,y;
   #pragma omp for schedule(dynamic,128)
   for(int j=0;j<count;j++){
    int i=base+j;
    x.parse(a[j],i,off,width);y.parse(b[j],i,off,width);
    bool bad=!ignore_kind&&x.letter!=y.letter;
    sa[j]=x.sector;sb[j]=y.sector;
    metadata+=bad;
    for(int k=0;k<width;k++){
     nonzero+=x.num[k]!=0;
     bool diff=x.den==y.den ? x.num[k]!=y.num[k] : x.num[k]*y.den!=y.num[k]*x.den;
     if(diff){
      if(mismatch<2)fprintf(stderr,"number differs row %d order %d\n",i,k-off);
      ++mismatch;bad=true;
     }
    }
    rowbad+=bad;
   }
  }
  for(int j=0;j<count;j++){
   auto known=name.emplace(sa[j],sb[j]);
   if(known.first->second!=sb[j])fail("sector %d has two names, row %d",sa[j],base+j);
   relabelled+=known.second&&sa[j]!=sb[j];
  }
 }
 if(!left.eof()&&left.peek()!=EOF)fail("long recovered table");
 if(!right.eof()&&right.peek()!=EOF)fail("long reference table");
 if(left.bad()||right.bad())fail("read error");
 printf("rows %d coefficients %ld nonzero %ld kind differences %ld sectors %zu with another name %ld unequal numbers %ld bad rows %ld wall %.3f cpu %.3f\n",n,long(n)*width,nonzero,metadata,name.size(),relabelled,mismatch,rowbad,seconds()-start,cpu());
 return rowbad?1:0;
}

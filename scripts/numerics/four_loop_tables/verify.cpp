#include "verify.h"
int main(int argc,char**argv){
 setvbuf(stdout,nullptr,_IOLBF,0);
 if(argc!=4)fail("verify SETTINGS WIDTH TABLE");
 return verify_table(Paths(argv[1]),atoi(argv[2]),argv[3])?0:1;
}

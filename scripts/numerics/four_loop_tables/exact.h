#pragma once
#include "common.h"
#include <gmpxx.h>
using Z=mpz_class;
struct Line {
 char letter;
 int sector;
 Z den,num[WW];
 void parse(string&src,int idx,int off,int width){
  if(src.size()<7||(src[0]!='R'&&src[0]!='M'))fail("row %d letter",idx);
  letter=src[0];
  char*pos=src.data()+1;
  auto word=[&](){
   while(*pos==' ')pos++;
   char*start=pos;
   while(*pos&&*pos!=' ')pos++;
   if(start==pos)fail("short row %d",idx);
   if(*pos)*pos++=0;
   return start;
  };
  auto decimal=[&](){
   char*end;long k=strtol(word(),&end,10);
   if(*end||k<INT_MIN||k>INT_MAX)fail("decimal row %d",idx);
   return int(k);
  };
  auto hex=[&](Z&z){if(mpz_set_str(z.get_mpz_t(),word(),16))fail("hex row %d",idx);};
  sector=decimal();hex(den);
  if(den<=0)fail("denominator row %d",idx);
  long start=long(decimal())+off;
  if(start<0||start>width)fail("order row %d",idx);
  int j=0;
  while(j<start)num[j++]=0;
  while(*pos==' ')pos++;
  while(*pos){
   if(j>=width)fail("too many numbers row %d",idx);
   hex(num[j++]);
   while(*pos==' ')pos++;
  }
  while(j<width)num[j++]=0;
 }
};

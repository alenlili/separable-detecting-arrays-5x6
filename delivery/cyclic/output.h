#pragma once
#include <cerrno>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <fcntl.h>
#ifdef _WIN32
#include <io.h>
#include <sys/stat.h>
#else
#include <unistd.h>
#endif
// C++14 does not have ios::noreplace. First reserve the name with
// O_EXCL. Reopen only for append, retaining the platform text format.
inline void fresh_file(std::ofstream &out,const std::string &name){
#ifdef _WIN32
    int handle=_open(name.c_str(),_O_CREAT|_O_EXCL|_O_WRONLY,_S_IREAD|_S_IWRITE);
    bool good=handle>=0&&_close(handle)==0;
#else
    int handle=::open(name.c_str(),O_CREAT|O_EXCL|O_WRONLY,0666);
    bool good=handle>=0&&::close(handle)==0;
#endif
    if(!good){
        std::cerr<<"Cannot create new file "<<name<<" ("<<std::strerror(errno)<<")"<<std::endl;
        std::exit(2);
    }
    out.exceptions(std::ios::failbit|std::ios::badbit);
    out.open(name,std::ios::out|std::ios::app);
}
template<class Rows>void save_table(const std::string&name,const Rows&rows){
    std::ofstream file;
    if(!name.empty())fresh_file(file,name);
    std::ostream &stream=name.empty()?std::cout:file;
    if(name.empty())stream<<"BEGIN TABLE"<<std::endl;
    for(auto &w:rows)for(int i=0;i<5;i++)stream<<w[i]<<(i==4?'\n':',');
    if(name.empty())stream<<"END TABLE"<<std::endl;
    else file.close();
}

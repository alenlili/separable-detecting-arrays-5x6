#define main main_order7_with_extra_checks
#include "../../delivery/check_order7.cpp"
#undef main
int main(int argc,char **argv){
    assert(argc==2);
    Order7::all(argv[1]);
}

int main(){
 for(seed=0;seed<5;seed++){
    cycleNo=0;
#ifdef CASE_WireMaster
    i=0;
#endif
#ifdef CASE_WireSlave
    i=0;
#endif
#ifdef CASE_GetChipID
    chipId=0;
#endif
    emit(0,0);setup();
    for(cycleNo=0;cycleNo<5;cycleNo++){
        emit(0,1);loop();
#ifdef CASE_WireSlave
        Wire.left=cycleNo*4;emit(0,2,Wire.left);Wire.receive(Wire.left);
        emit(0,3);Wire.request();
#endif
    }
 }
}

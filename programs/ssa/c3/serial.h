// Same records as the user-mode harness, hex encoded on the ROM console.
// Avoid a large buffer. No framework, flash writes or external peripheral calls.
extern void uart_tx_one_char(unsigned char);
extern void uart_tx_wait_idle(unsigned char);
extern char selector[];
static void print_text(const char *p){
    while(*p)uart_tx_one_char(*p++);
}
static void print_word(u w){
    for(int k=28;k>=0;k-=4)uart_tx_one_char("0123456789abcdef"[(w>>k)&15]);
}
static void begin(void){
    print_text("\nR2R begin " BUILD_ID " ");
    print_text(selector);
    uart_tx_one_char('\n');
}
__attribute__((noreturn)) static void finish(u status){
    print_text("\nR2R end ");print_word(status);uart_tx_one_char('\n');
    uart_tx_wait_idle(0);
    for(;;)asm volatile("wfi");
}
static void emit(u x){
    if(used>=170000)finish(95);
    if(used && !(used%16))uart_tx_one_char('\n');
    print_word(x);used++;
}

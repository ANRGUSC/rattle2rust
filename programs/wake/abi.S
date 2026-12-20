.section .text.host,"ax"
.global operation, sleep_now, unexpected
operation:
  ret
sleep_now:
  j sleep_now
unexpected:
  j unexpected

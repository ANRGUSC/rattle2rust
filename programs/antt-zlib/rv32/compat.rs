extern crate alloc;
fn zero_bytes(n: usize) -> alloc::vec::Vec<u8> { alloc::vec![0; n] }
fn chunk_at_mut<const N: usize>(s: &mut [u8], at: usize) -> &mut [u8; N] {
    (&mut s[at..at + N]).try_into().unwrap()
}
struct Lanes<const N: usize>([u8; N]);
type u8x16 = Lanes<16>;
type u8x32 = Lanes<32>;
impl<const N: usize> Lanes<N> {
    fn from_slice(s: &[u8]) -> Self { Self(s[..N].try_into().unwrap()) }
    fn to_array(self) -> [u8; N] { self.0 }
    fn simd_eq(self, other: Self) -> Mask {
        let mut bits = 0;
        for i in 0..N { bits |= ((self.0[i] == other.0[i]) as u64) << i; }
        Mask(bits)
    }
}
struct Mask(u64);
impl Mask {
    fn to_bitmask(self) -> u64 { self.0 }
}

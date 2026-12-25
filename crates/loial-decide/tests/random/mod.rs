/// A small generator of random numbers, so that a failure can be repeated from its seed.
pub struct Random(pub u64);

impl Random {
    pub fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % limit as u64) as usize
    }

    pub fn some_below(&mut self, limit: usize, most: usize) -> Vec<usize> {
        if limit == 0 {
            return Vec::new();
        }
        (0..self.below(most + 1)).map(|_| self.below(limit)).collect()
    }
}

structure RingBuf where
  cap : Nat
  len : Nat
  h_inv : len <= cap

def popBuf (b : RingBuf) : RingBuf :=
  { cap := b.cap, len := b.len - 1, h_inv := by have := b.h_inv; omega }

theorem pop_preserves_cap (b : RingBuf) : (popBuf b).cap = b.cap := rfl
theorem pop_never_exceeds_cap (b : RingBuf) : (popBuf b).len <= b.cap := (popBuf b).h_inv

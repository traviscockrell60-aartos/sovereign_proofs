def expectedBytes (n b s : Nat) : Nat := (n / b) * s

theorem q4_0_exact (k : Nat) :
    expectedBytes (k * 32) 32 18 = k * 18 := by
  unfold expectedBytes
  rw [Nat.mul_div_cancel k (by decide)]

theorem neon_safe (len n b s : Nat)
    (h : expectedBytes n b s <= len) :
    (n / b) * s <= len := h

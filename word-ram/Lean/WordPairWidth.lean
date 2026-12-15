import WordRAMScan

/-! The local four-sender query uses logarithmic words, with absolute
centered coordinates at most four, even when the shared origin is huge. -/
namespace WordPairWidth
open WordRAM

def bits (size : Nat) := (size+1).log2 + 10

theorem small_room {w size : Nat} (h : w ≤ size) : Room (bits size) 4 1 4 w := by
  have below : size + 1 < 2 ^ ((size+1).log2 + 1) :=
    (Nat.log2_lt (by omega)).mp (by omega)
  rw [Nat.pow_add] at below
  have capacity : 2 ^ bits size = 1024 * 2 ^ ((size+1).log2) := by
    unfold bits
    rw [Nat.pow_add, Nat.mul_comm]
  constructor <;> simp only [Small,gramMax,capacity] <;> omega

theorem field_address {i size : Nat} (h : i ≤ size) : Small (bits size) i := by
  have below : size + 1 < 2 ^ ((size+1).log2 + 1) :=
    (Nat.log2_lt (by omega)).mp (by omega)
  unfold Small bits
  rw [Nat.pow_add] at below ⊢
  omega

theorem exact_charge (r w : Nat) : queryCost r w 4 = 8 + 387*r + 77*w := by
  unfold queryCost quadCost inspectCost
  omega

#print axioms small_room
#print axioms field_address
#print axioms exact_charge
end WordPairWidth

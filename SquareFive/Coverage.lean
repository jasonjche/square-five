module
public import SquareFive.Search
@[expose] public section
namespace SquareFive
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

-- Existence of the three representations is certified with a bit per sum.
def row (i : Nat) : Nat := (sq >>> (i*i)) <<< (2*i*i)

def masks : Nat → Nat × Nat × Nat
  | 0 => (0,0,0)
  | n+1 =>
    let p := masks n
    (p.1 ||| row n, p.2.1 ||| (p.1 &&& row n), p.2.2 ||| (p.2.1 &&& row n))

def covers : Nat → Bool
  | 0 => true
  | n+1 => sq.testBit (n*n) && (if n < 368 then rev.testBit (135369 - n*n) else true)
             && covers n

theorem covered : covers 412 = true := by decide +kernel
theorem tally : ((masks 261).2.2 &&& low 135369) = keys := by decide +kernel
end SquareFive

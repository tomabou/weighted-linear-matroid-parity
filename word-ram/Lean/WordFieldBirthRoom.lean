import WordFieldBirthWrite
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}

namespace Account
variable {V':Store} {M':Nat→Int} {U:File b} {loss:Option Nat} {gate:Option (Stamp.Birth F P)}
  {todo:List Nat} {X:ParityPrice.Lex P}

namespace Rise
open Raw.Birth (Packet leftPrice rightPrice)
open Centers (Row)
variable {z old:Sheet F P} {d₀ sender:Nat} {g:Bool}

open WordAudit (blockCount blockWidth blockDims)
open WordRenewRoom (cap)

theorem fiveOK {b K w : Nat} (s:Small b (5*K+6400*w+128)):Linear.RoomFor b 5 1 K w 1 1:=by
  have c (z : Nat) (le : z≤64) : Small b z := s.down (by omega)
  have a := nat_fits (c 1 (by decide))
  refine ⟨c _ (by decide),c _ (by decide),a,a,a,s.down (by omega),s.down (by omega),
    c _ (by decide),s.down ?_,⟨s.down ?_,s.down ?_,s.down ?_⟩⟩
  all_goals try unfold gramMax
  all_goals omega
theorem physical {d W cold : Nat} (legal : u.Legal) (weights : W≤(u.n+2)^d)
    (size : Small cold 5000) :
    let b := WordGlobalWidth.bits cold d u.n
    let w := blockWidth (grand u)
    Linear.RoomFor b 5 1 (cap u W) w 1 1 := by
  let b := WordGlobalWidth.bits cold d u.n
  let w := blockWidth (grand u)
  let n := u.n+2
  have gn : grand u≤2*u.n := by
    have h := legal.2.1
    unfold grand ParityPriceDigits.count Input.n at *
    omega
  have gp : 1≤grand u := by have h:=legal.1;unfold grand;omega
  have ⟨w1,_,_,sq⟩ := blockDims gp
  have w8 : w≤8*u.n := by
    have leaf : w≤w*w := Nat.le_mul_of_pos_right w w1
    change w*w≤4*grand u at sq
    omega
  have n2 : 4≤n := by unfold n;have h:=legal.2.1;have h2:=legal.1;unfold Input.n at *;omega
  have np : 1≤n := by omega
  have m1 : 5*grand u≤n^3 := by
    have q := Nat.mul_le_mul_right n (show 16≤n*n from Nat.mul_le_mul n2 n2)
    rw [show n^3=n*n*n by ring]
    unfold n at *
    omega
  have a := WordGlobalWidth.cut (cold:=cold) legal weights 4 (by decide)
  have b' := WordGlobalWidth.address (d:=d) (n:=u.n) (j:=4) size (by decide)
  have nk : 5*cap u W≤(32*maxPrice u W)*n^3 := by
    have z := Nat.mul_le_mul_left (32*maxPrice u W) m1
    unfold WordRenewRoom.cap
    convert z using 1
    ring
  have pad : 6400*w+128≤5000*n^3 := by
    have z := Nat.mul_le_mul_right n (show 16≤n*n from Nat.mul_le_mul n2 n2)
    rw [show n^3=n*n*n by ring]
    unfold n at *
    omega
  have hsum : 5*cap u W+6400*w+128 < 2^b := by
    change (32*maxPrice u W)*n^4<2^b at a
    change 5000*n^4<2^b at b'
    have v : n^3*2≤n^4 := by
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    have aa := Nat.mul_le_mul_left (32*maxPrice u W) v
    have bb := Nat.mul_le_mul_left 5000 v
    rw [show (32*maxPrice u W)*(n^3*2)=2*((32*maxPrice u W)*n^3) by ring] at aa
    rw [show 5000*(n^3*2)=2*(5000*n^3) by ring] at bb
    omega
  exact fiveOK hsum

theorem tariff (n m:Nat) (pos:1≤n) (bound:m≤2000*n+10) :
    charge (blockCount n) (blockWidth n) m ≤ 8000000*(n*blockWidth n) := by
  let r:=blockCount n
  let w:=blockWidth n
  have ⟨lo,le,_,sq⟩:=blockDims pos
  have sw : w ≤ 4*n := le_trans (Nat.le_mul_of_pos_left _ lo) sq
  have nw : n≤n*w:=Nat.le_mul_of_pos_right _ lo
  have price (v : Nat) (ok : v≤3700000*n) : r*v ≤ 3700000*(n*w) :=
    Nat.le_trans (Nat.mul_le_mul le ok) (by apply Nat.le_of_eq;ring)
  have tag (k m : Nat) (low : k=1 ∨ k=5) (hi : m≤2011*n) :
      Dynamic.fee r w m k ≤ 3900000*(n*w) := by
    have d : layerCost w m k+3≤3700000*n := by
      rcases low with rfl|rfl <;>unfold layerCost digitFee offFee entryFee diagFee quadCost <;> omega
    have pp:=price _ d
    unfold Dynamic.fee insertCost Linear.primFee;omega
  have j:=tag 5 m (by decide) (by omega)
  have l:=tag 1 (m+1) (by decide) (by omega)
  change charge r w m ≤ 8000000*(n*w)
  unfold charge;omega

#print axioms physical
#print axioms tariff
end Rise
end Account
end Bias
end WordRAM.Native

import WordBiasAppend
import WordRenewRoom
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


namespace Origin
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
variable {K n d : Nat} {X Y : ParityPrice.Lex P} {α β : Nat→Int}
    {z t : Int} {v : Coord→Int} {D : File b}

open Bias (Focused)
open Virtual (StateOf vector prices)
open WordAudit.Clock.Cap (Offer)

open WordAudit (blockWidth blockCount blockDims)
open WordRenewRoom (cap)

theorem roomAt {d cold:Nat} (legal:u.Legal) (weights:W≤(u.n+2)^d)
    (size:Small cold 5000) :
    let b:=WordGlobalWidth.bits cold d u.n
    let w:=blockWidth (grand u)
    let K:=cap u W
    RoomFor b 4 1 K w 1 1 ∧ RoomFor b 3 1 K w 1 1 ∧ RoomFor b 1 1 K w 2 2 ∧
    2*maxPrice u W≤K := by
  let b:=WordGlobalWidth.bits cold d u.n
  let w:=blockWidth (grand u)
  let K:=cap u W
  obtain ⟨_,p⟩:=WordRenewRoom.physical legal weights size
  obtain ⟨s,qs⟩:=WordRenewRoom.queryPhysical legal weights size
  have sz {i:Nat} (le:i≤16) : Small b i:=p.digit.down le
  have two:Fits b 2:=sz (by decide)
  have gp:1≤grand u:=by have:=legal.1;unfold grand;omega
  have hi:2*maxPrice u W≤K:=by
    have h:=(WordRenewRoom.sufficient legal W).2
    have h':=Nat.le_mul_of_pos_left (maxPrice u W + maxPrice u W) gp
    change _≤cap u W;omega
  refine ⟨⟨sz (by decide),p.coef,p.scalar,p.divisor,p.square,?_,p.slot,p.digit,p.bulk,s⟩,
    p,⟨p.coef,p.coef,two,two,sz (by decide),?_,p.slot,p.digit,p.bulk,
    ⟨s.digitSum.down (by decide),s.gramSum.down ?_,s.quadSum.down ?_⟩⟩,hi⟩
  · simpa only [Nat.one_mul] using qs
  · simpa only [Nat.one_mul] using p.slot
  all_goals simp only [Nat.one_mul];omega

theorem tariff (n m:Nat) (pos:1≤n) (bound:m≤2000*n+10) :
    fee (blockCount n) (blockWidth n) m ≤ 2000000*(n*blockWidth n) ∧
    Bias.fee (blockCount n) (blockWidth n) m ≤ 4000000*(n*blockWidth n) := by
  let r:=blockCount n
  let w:=blockWidth n
  have ⟨lo,le,_,sq⟩:=blockDims pos
  have sw : w ≤ 4*n := le_trans (Nat.le_mul_of_pos_left _ lo) sq
  have nw : n≤n*w:=Nat.le_mul_of_pos_right _ lo
  have price (v : Nat) (ok : v≤1800000*n) : r*v ≤ 1800000*(n*w) :=
    Nat.le_trans (Nat.mul_le_mul le ok) (by apply Nat.le_of_eq;ring)
  have charge (k m : Nat) (low : k=1 ∨ k=3 ∨ k=4) (hi : m≤2011*n) :
      Dynamic.fee r w m k ≤ 1900000*(n*w) := by
    have d : layerCost w m k+3≤1800000*n := by
      rcases low with rfl|rfl|rfl <;>unfold layerCost digitFee offFee entryFee diagFee quadCost <;> omega
    have pp:=price _ d
    unfold Dynamic.fee insertCost Linear.primFee;omega
  have i:=charge 4 m (by decide) (by omega)
  have j:=charge 3 m (by decide) (by omega)
  have l:=charge 1 (m+1) (by decide) (by omega)
  change fee r w m ≤ 2000000*(n*w) ∧ Bias.fee r w m ≤ 4000000*(n*w)
  unfold fee Bias.fee;omega

#print axioms roomAt
#print axioms tariff
end Origin
end WordRAM.Native

import WordFieldBirthStartup
import WordHighTariff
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

open Centers (Assembled addressPair)
variable {base N start : Nat} {tag ctr : Nat→Nat} {buf:Nat→Nat→Int}
  {rd:Ready sc u old}

open Low32 (Const)
open Low32.Ingest (bit)
open Low32.Chrono.Tint (Reads load)
open Low32.Chrono.Tint.Photo (Archive shows)
open WordWide (lit)
open Raw.Affine (boss oldTip)
variable {ρ:Env b} {e e₁ e₂:Expr} {val:Int} {slot page:Nat}

open Low32.Chrono (tracks)
open Low32.Chrono.Tint (Model number)
open PortBill renaming physical → capacityN
open WordBootGate (save captureAt ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Reentry (ReadyFile)
open Seeds (Kept)
variable {limit price:Nat}

open Seeds (test stepped branch jump)

open Low32.Chrono (Index)
open Low32.Chrono.Relay (Live)
open Low32.Salary.Roster.Journal (Placed)

open Pay (Pool Current)
open Low32.Chrono.Tint.Photo (Taken)
open Centers (Archived Intact)

open Pay.Cycle (Fixed labelAtRow)

open Low32.Salary.Gather (desc)
open Pay.Cycle (groupBill groupCount pairCode Untouched)
open Reentry (Restarted)
open Centers (output Catalog phaseFee)
variable {c:Cursor sc u} {cold:Nat}
open WordAudit (blockCount blockWidth blockDims)
variable {ls:List (Invoice F P)}

def phaseUnit (u:Input F P):=grand u*(grand u*blockWidth (grand u))
def priceAt (u:Input F P):=unit (grand u)
def perEvent (u:Input F P) (e:Sheet F P × Sheet F P):=
  135+2000000*(grand u*blockWidth (grand u))+tickets u e

theorem event (legal:u.Legal) (bound:m≤2000*grand u+10):
    149+birthFee (blockCount (grand u)) (blockWidth (grand u)) m+5600*capacityN u.n+
      (Raw.birth old a).length*priceAt u≤perEvent u (old,a):=by
  have rate:=Account.tipCost _ _ (WordAudit.sizes legal).1 bound
  simp only [perEvent,tickets,priceAt];omega

theorem posted (p:Phase c ls) (legal:u.Legal):
    ((Raw.edges (contactAt c).x ls).map (perEvent u)).sum ≤400000000*phaseUnit u:=by
  have pos:=(WordAudit.sizes legal).1
  let n:=grand u
  let w:=blockWidth n
  have base:1≤n*w:=Nat.mul_pos pos (blockDims pos).1
  have eq (s:List (Invoice F P)):((Raw.edges (contactAt c).x s).map (perEvent u)).sum=
      s.length*(135+2000000*(n*w))+((Raw.edges (contactAt c).x s).map (tickets u)).sum:=by
    induction s with
    | nil=>simp [Raw.edges]
    | cons r s ih=>
      simp only [Raw.edges,List.map_cons,List.sum_cons,List.length_cons,ih]
      rw [Nat.succ_mul s.length]
      change (135+2000000*(n*w)+_) + _=_
      omega
  rw [eq]
  have cost:=billed p legal
  have upper:=Nat.mul_le_mul p.bound.1 (show 135+2000000*(n*w)≤2000135*(n*w) by omega)
  change _≤(32*n)*(2000135*(n*w)) at upper
  rw [show 32*n*(2000135*(n*w))=64004320*(n*(n*w)) by ring] at upper
  change _≤330000000*(n*(n*w)) at cost
  change _≤400000000*(n*(n*w))
  omega

theorem startupTariff (en:Enabled T sc u (after c)):
    startupCost c (blockCount (grand u)) (blockWidth (grand u)) (priceAt u) ≤
      200000000*phaseUnit u:=by
  let n:=grand u
  let r:=blockCount n
  let w:=blockWidth n
  let N:=capacityN u.n
  let z:=after c
  let L:=2000*n+10
  obtain ⟨pos,_,sz⟩:=WordAudit.sizes en.legal
  obtain ⟨axesBound,cutBound,_⟩:=Centers.inventory en
  have phase:=Centers.tariff en
  change phaseFee c r w≤300000*(n*n*w) at phase
  rw [Nat.mul_assoc n n w] at phase
  have pair:Pay.Cycle.pairRate r w L≤4000000*(n*w):=by
    have cap:= (Origin.tariff n L pos (Nat.le_refl _)).2
    change Bias.fee r w L ≤ 4000000*(n*w) at cap
    unfold Pay.Cycle.pairRate
    unfold Bias.fee at cap
    omega
  have width:1≤w:=(blockDims pos).1
  have full:n≤n*(n*w):=Nat.le_mul_of_pos_right _ (Nat.mul_pos pos width)
  have num:=Pay.Cycle.firstLe z N
  have pc:=Nat.mul_le_mul (Nat.le_trans num axesBound) pair
  rw [show 6*n*(4000000*(n*w))=24000000*(n*(n*w)) by ring] at pc
  have plus:(Raw.plus z).length≤6*n:=Nat.le_trans (List.length_filter_le _ _) axesBound
  have sc:=Nat.mul_le_mul_right (unit n) plus
  rw [show 6*n*(unit n)=48000000*(n*(n*w)) by unfold unit;unfold w;ring] at sc
  have scan:=Nat.mul_le_mul sz
    (show 24+load (Pay.Cycle.pairSel true)≤10000 by decide)
  change _≤128*n*10000 at scan
  change N≤128*n at sz
  change z.book.cs.length≤2*n at cutBound
  change phaseFee c r w+(58+42*(N+1)+92*z.book.cs.length)+
    (14+170*N+(Raw.plus z).length*unit n)+groupBill true z z z N r w L ≤200000000*(n*(n*w))
  unfold groupBill Pay.Cycle.tariff
  unfold groupCount at pc
  change N*(24+load (Pay.Cycle.pairSel true))≤_ at scan
  omega
#print axioms posted
#print axioms startupTariff
end Rise
end Account
end Bias
end WordRAM.Native

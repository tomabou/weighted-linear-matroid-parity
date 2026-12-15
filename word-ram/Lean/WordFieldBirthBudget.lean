import WordFieldBirthLoop
import WordFieldDirectBill
import WordAuditScan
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

open WordAudit (blockCount blockWidth blockDims)
open WordRenewRoom (cap)

def unit (n:Nat):=8000000*(n*blockWidth n)

theorem roomAt {cold e:Nat} (legal:u.Legal) (weights:W≤(u.n+2)^e)
    (size:Small cold 5000):
    let b:=WordGlobalWidth.bits cold e u.n
    let G:=grand u
    Room b (blockWidth G) (cap u W) (blockCount G) (2000*G+10) (unit G) ∧
      2*maxPrice u W≤cap u W:=by
  obtain ⟨_,short,dual,high⟩:=Origin.roomAt legal weights size
  have wide:=physical legal weights size
  have pos:0<grand u:=by have:=legal.1;unfold grand;omega
  have space:Small (WordGlobalWidth.bits cold e u.n) (2000*grand u+10):=by
    apply (WordGlobalWidth.address (d:=e) (n:=u.n) (j:=1) size (by decide)).down
    have:=legal.2.1
    unfold grand ParityPriceDigits.count Input.n at *
    rw [Nat.pow_one]
    omega
  refine ⟨⟨⟨short,dual,space,?_⟩,wide,?_⟩,high⟩
  · intro j hj
    have:= (Origin.tariff _ j pos (by omega)).2;unfold unit;omega
  exact fun j hj=>tariff _ _ pos (by omega)

variable {ls:List (Invoice F P)} {c:Cursor sc u}
def tickets (u:Input F P) (e:Sheet F P × Sheet F P):=
  14+5600*capacityN u.n+(Raw.birth e.1 e.2).length*unit (grand u)

theorem book (u:Input F P) (z:Sheet F P) (ls:List (Invoice F P)):
    ((Raw.edges z ls).map (tickets u)).sum =
      (14+5600*capacityN u.n)*ls.length+
        ((Raw.edges z ls).flatMap fun e=>Raw.birth e.1 e.2).length*unit (grand u):=by
  induction ls with
  | nil=>simp [Raw.edges]
  | cons a ls ih=>
    simp only [Raw.edges,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_cons,List.length_append,
      ih,Nat.add_mul,Nat.mul_add,Nat.mul_one,tickets]
    omega

theorem billed (p:Phase c ls) (legal:u.Legal):
    ((Raw.edges (contactAt c).x ls).map (tickets u)).sum ≤
      330000000*(grand u*(grand u*blockWidth (grand u))):=by
  have ⟨pos,_,sz⟩:=WordAudit.sizes legal
  have len:=p.bound.1
  have reg:=(Account.reserved p).1
  unfold Account.roster at reg
  rw [List.length_append] at reg
  have lo:=(blockDims pos).1
  have sq:grand u≤grand u*blockWidth (grand u):=Nat.le_mul_of_pos_right _ lo
  rw [book,unit]
  have step:14+5600*capacityN u.n≤720000*(grand u*blockWidth (grand u)):=by omega
  have fixed:=Nat.mul_le_mul step len
  have flux:=Nat.mul_le_mul_right (8000000*(grand u*blockWidth (grand u)))
    (Nat.le_trans (Nat.le_add_left _ _) reg)
  apply Nat.le_trans (Nat.add_le_add fixed flux)
  have eq: (720000*(grand u*blockWidth (grand u)))*(32*grand u)+38*grand u*
      (8000000*(grand u*blockWidth (grand u))) = 327040000*(grand u*(grand u*blockWidth (grand u))):=by ring
  rw [eq];omega

#print axioms roomAt
#print axioms billed
end Rise
end Account
end Bias
end WordRAM.Native

import WordFieldBirthNative
import WordHighPass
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


theorem Residue.plane (s:Residue old H D) (p:Nat) (sp:Small b p) (ne:p≠13)
    (j k:Nat):get D.main .gram p j k=get H.main .gram p j k:=by
  have u:=s.other p sp ne (idx b j).val (idx b j).isLt (idx b k).val (idx b k).isLt
  unfold get at u
  rw [show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt),
    show idx b (idx b k).val=idx b k from Fin.ext (idx_eq (idx b k).isLt)] at u
  exact u

theorem Residue.column (s:Residue old H D) (sm:Small b 66) (k:Nat) (lo:2<k) (hi:k≤66) (j:Nat):
    get D.main .gram 13 j k=get H.main .gram 13 j k:=by
  have u:=s.high (idx b j).val (idx b j).isLt k (sm.down hi) (.inr lo)
  unfold get at u
  rw [show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] at u
  exact u

theorem Residue.archive (s:Residue old H D) (sm:Small b 66) (a:Archived H.main z base N):
    Archived D.main z base N:=
  ⟨(s.column sm 3 (by decide) (by decide) 0).trans a.anchor,
    fun _ h=>(s.column sm 4 (by decide) (by decide) _).trans (a.whereAt _ h)⟩

def activeID (h:Mem b) (i:Nat):Nat:=(get h .gram 13 (i+1) 1).toNat

theorem recover (s:Residue old H D) (sm:Small b 66)
    (e:Intact V M m V' M') (le:m≤n) (ledger:Ledger H sc u old V M dec m [])
    (taken:Taken H.main old N) (current:Current H.main N a)
    (roles:Live H.main N a.line.desk.s)
    (focus:Focused sc u a V M dec m d) (mark:get H.main .gram 13 0 1=d):
    Pool D sc u old a V' M' dec n N d (activeID H.main):=by
  have g:=s.plane 28 (sm.down (by decide)) (by decide)
  have h:=s.plane 8 (sm.down (by decide)) (by decide)
  refine ⟨⟨⟨fun i m=>(g _ _).trans (taken.plus _ m),fun i m=>(g _ _).trans (taken.idle _ m),
    fun i m=>(g _ _).trans (taken.mark _ m),fun i m _ u v=>(g _ _).trans (taken.prev i m _ u v)⟩,
    fun i m=>(g _ _).trans (taken.present _ m)⟩,
    ⟨fun i m=>(h _ _).trans (current.active _ m),fun i m=>(h _ _).trans (current.pin _ m),
      fun i m=>(h _ _).trans (current.marks _ m),fun i m=>(h _ _).trans (current.idle _ m)⟩,
    ⟨fun j sj=>?_,fun i p=>?_,roles.room⟩,?_,Pay.Cycle.liftFocus e le focus,?_,
    (s.high 0 small_zero 1 (sm.down (by decide)) (by decide)).trans mark⟩
  · rw [h];exact roles.toTable j sj
  · unfold Low32.Chrono.Relay.parent Low32.Chrono.Relay.key
    rw [h];exact roles.valid _ p
  · intro i hi
    obtain ⟨v,eq,row⟩:=(ledger.send _ hi (by simp)).1
    rw [activeID,eq,Int.toNat_natCast]
    exact e.label le row
  intro i hi
  obtain ⟨v,eq,_⟩:=(ledger.send _ hi (by simp)).1
  rw [s.sender i hi,activeID,eq,Int.toNat_natCast]

#print axioms recover
end Rise
end Account
end Bias
end WordRAM.Native

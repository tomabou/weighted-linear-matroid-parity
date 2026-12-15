import WordFieldSeedArchived
import WordFieldBirthFresh
import WordHighRefresh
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

def baseOf (c:Cursor sc u):=Reentry.size c+(after c).book.cs.length
def pre (c:Cursor sc u):=output c+2*(Raw.plus (after c)).length
def beginAt (c:Cursor sc u):=pre c+groupCount true (after c) (after c) (after c) (capacityN u.n)

/-- Initialization writes only metadata in columns 1 through 4 of row bank 13.
Raw-price metadata, .gram13 0 1, columns ≥5 and all other pages stay fixed. -/
structure Frame (H D:File b):Prop where
  other:∀p,Small b p→p≠13→∀j k,get D.main .gram p j k=get H.main .gram p j k
  raw:∀j,Small b j→get D.main .gram 13 j 0=get H.main .gram 13 j 0
  org:get D.main .gram 13 0 1=get H.main .gram 13 0 1
  high:∀k,Small b k→4<k→∀j,Small b j→get D.main .gram 13 j k=get H.main .gram 13 j k

theorem Frame.build (sm:Small b 66) (fr:∀j,Small b j→∀t,Small b t→∀k,Small b k→
    j≠13 ∨ k=0 ∨ (t=0 ∧ k≤2) ∨ k>4 ∨ (t≠0 ∧ k=3)→
    get D.main .gram j t k=get H.main .gram j t k):Frame H D:=by
  have s:Small b 13:=sm.down (by decide)
  refine ⟨?_,fun j sj=>fr _ s j sj _ small_zero (by omega),
    fr _ s _ small_zero _ (sm.down (by decide)) (by decide),
    fun k sk hi j sj=>fr _ s _ sj _ sk (by omega)⟩
  intro p sp ne j k
  have u:=fr p sp (idx b j).val (idx b j).isLt (idx b k).val (idx b k).isLt (.inl ne)
  unfold get at u
  rw [show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt),
    show idx b (idx b k).val=idx b k from Fin.ext (idx_eq (idx b k).isLt)] at u
  exact u

theorem Frame.more {work:Nat→Bool} (fr:Frame H D) (sm:Small b 66)
    (p:Untouched D.main U.main work 3):Frame H U:=
  ⟨fun _ sp ne _ _=>(p.plane _ sp ne _ _).trans (fr.other _ sp ne _ _),
   fun _ sj=>(p.column sm 0 (by decide) (by decide) _).trans (fr.raw _ sj),
   (p.column sm 1 (by decide) (by decide) _).trans fr.org,
   fun _ sk hi _ sj=>(p.keep _ (sm.down (by decide)) _ sj _ sk (by intro a b;omega)).trans
     (fr.high _ sk hi _ sj)⟩

theorem Frame.current (fr:Frame H D) (sm:Small b 66) (p:Current H.main N a):Current D.main N a:=by
  have g:=fr.other 8 (sm.down (by decide)) (by decide)
  exact ⟨fun i m=>(g _ _).trans (p.active _ m),fun i m=>(g _ _).trans (p.pin _ m),
    fun i m=>(g _ _).trans (p.marks _ m),fun i m=>(g _ _).trans (p.idle _ m)⟩

theorem startCount (c:Cursor sc u) :
    beginAt c≤46*grand u+2:=by
  obtain ⟨ok,_,_,act⟩:=(cycle c).2.2.2.2
  have dim : (axes (after c)).length≤6*grand u:=(ok.state.bounded act).2
  have:=Pay.Cycle.firstLe (after c) (capacityN u.n)
  have:=Seeds.capacity c
  unfold beginAt pre;omega

theorem beginData (en:Enabled T sc u (after c))
    (sz:Small b (capacityN u.n))
    (s:Restarted c H r w K V M) (fr:Frame H D)
    {L:Store} {S:Nat→Int}
    (p:Intact V M (Reentry.size c) L S)
    (g:Intact L S (output c) V' M')
    (cat:Catalog sc u (after c) L S (desc w (grand u)) (Reentry.source c) (Reentry.size c)
       (axes (after c)).length):
    Pay.Cycle.Pending sc u true (after c) (after c) (after c) buf V' M' (desc w (grand u))
      (pre c) (baseOf c) D.main:=by
  have den:=Low32.Chrono.dense en.reached.authorized.1 (Packed.renew c)
  have reg:=cat.bank (fun i m=>(den i).mp m)
  have up:output c≤pre c:=Nat.le_add_right _ _
  have hi:Reentry.size c≤output c:=by unfold output;omega
  refine Pay.Cycle.pendingStart (reg.keep g up) ?_
  intro i mi
  have l:=s.prices i mi
  have slot:=(fr.raw _ (sz.down ((Packed.high en.legal en.reached).2 i mi))).trans (s.dir.row _ mi)
  exact ⟨_,slot,g.label up (p.label hi l)⟩

#print axioms startCount
#print axioms beginData
end Rise
end Account
end Bias
end WordRAM.Native

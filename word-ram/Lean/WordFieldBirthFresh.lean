import WordFieldBirthFixed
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

open Pay.Cycle (Untouched)
variable {jobs pairs : Nat→Bool}

/-- The two raw-price passes may overwrite slot zero, including a tip
installed just before the sender walk. Rebuild every price claim from the
newly certified raw bank; the sender columns are literally untouched. -/
theorem afterFresh (rd:Ready sc u a) (sm:Small b 66)
    (log:Ledger H sc u a V M dec m []) (data:Intact V M m V' M') (le:m≤n)
    (done:Fixed sc u z a buf V' M' dec n base D.main)
    (both:∃h,Untouched H.main h jobs 0 ∧ Untouched h D.main pairs 3):
    Ledger D sc u a V' M' dec n []:=by
  obtain ⟨h,p,q⟩:=both
  constructor
  · intro i pos no
    obtain ⟨l,t⟩:=log.send i pos no
    exact ⟨l.move le data ((q.column sm 1 (by decide) (by decide) _).trans
        (p.column sm 1 (by decide) (by decide) _)),
      t.move le data ((q.column sm 2 (by decide) (by decide) _).trans
        (p.column sm 2 (by decide) (by decide) _))⟩
  intro k mk
  obtain ⟨m,r⟩:=tipIdle rd mk
  exact ⟨_,done.2.1 _ m r,done.1.raw _ m r⟩

theorem originKept (sm:Small b 66)
    (both:∃h,Untouched H.main h jobs 0 ∧ Untouched h D.main pairs 3):
    get D.main .gram 13 0 1=get H.main .gram 13 0 1:=by
  obtain ⟨h,p,q⟩:=both
  exact (q.column sm 1 (by decide) (by decide) _).trans (p.column sm 1 (by decide) (by decide) _)

#print axioms afterFresh
end Rise
end Account
end Bias
end WordRAM.Native

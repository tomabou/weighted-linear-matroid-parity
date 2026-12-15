import WordFieldBirthPool
import WordHighRun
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


theorem Residue.fixed (s:Residue old H D) (sm:Small b 66)
    (e:Intact V M m V' M') (le:m≤n) (a:Fixed sc u z old buf V M dec m base H.main):
    Fixed sc u z old buf V' M' dec n base D.main:=by
  have v:=roll a.1 e le
  have eq:labelAtRow D.main 3=labelAtRow H.main 3:=by
    funext i;rw [labelAtRow,labelAtRow,s.column sm 3 (by decide) (by decide)]
  have raw (i:Nat)(mi:i∈axes old):labelAtRow D.main 0 i=labelAtRow H.main 0 i:=by
    rw [labelAtRow,labelAtRow,s.raw _ mi]
  refine ⟨⟨v.fixed,?_,?_⟩,?_,?_⟩
  · intro i mi sl;rw [raw i mi];exact v.raw i mi sl
  · rw [eq];exact v.group
  · intro i mi sl;rw [raw i mi,s.raw i mi];exact a.2.1 _ mi sl
  intro i mi sl ex
  rw [eq,s.column sm 3 (by decide) (by decide)]
  exact a.2.2 _ mi sl ex

theorem directory (en:Enabled T sc u old) (a:Fixed sc u z old buf V M dec m base H.main)
    (book:Archived H.main z base (capacityN u.n+1))
    (focus:get H.main .gram 13 0 1=d):
    Layout H z old base d (labelAtRow H.main 0) (labelAtRow H.main 3):=by
  refine ⟨book.anchor,focus,a.2.1,a.2.2,?_⟩
  intro i mi ex
  have q:=book.whereAt i (Nat.succ_lt_succ ((Packed.high en.legal en.reached).2 _ mi))
  rw [ite_eq_left ex,Centers.receipt,Int.natCast_add] at q
  exact q

/-- Entire caller handoff to the two remaining raw and center passes. -/
theorem registered (front tail:List Code) (pc:Small b (front.length+124))
    (en:Enabled T sc u old) (input:WordSize.Axis.Integers sc u W) (big:2*maxPrice u W≤K)
    (tr:Debit rd G a E bill) (step:rd.step=some a)
    (nreg:Probe.index σ 19=capacityN u.n)
    (a₀:Ready sc u z) (st:Raw.Stable z.book old)
    (bank:Raw.LowBank sc (grand u) z.book buf)
    (record:Fixed sc u z old buf V M dec m base H.main)
    (src:Ledger H sc u old V M dec m [])
    (focus:Focused sc u a V M dec m d) (cover:WordRoll.Covers dec (grand u))
    (photo:Taken H.main old (capacityN u.n)) (ar:Archived H.main z base (capacityN u.n+1))
    (mark:get H.main .gram 13 0 1=d)
    (cur:Current H.main (capacityN u.n) a) (model:Model H.main (capacityN u.n) a.line.desk)
    (top:Placed H.main a) (ix:Index H.main (capacityN u.n) a.book)
    (live:Live H.main (capacityN u.n) a.line.desk.s)
    (cfg:Const H.env) (dig:atReg H.env .dig 0) (hit:atReg H.env .hit m)
    (flag:atReg H.env .blk (Stamp.added old bill).toNat)
    (tab:TripleTable H V M m r w K)
    (pair:RoomFor b 2 1 K w 1 1)
    (room:Room b w K r limit price) (space:m+1+2*(Raw.birth old a).length≤limit):
    let l:=m+(Stamp.added old bill).toNat+2*(Raw.birth old a).length
    ∃D q V' M',Run C I (front++cycleAt front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+125))) q ∧
      q≤149+birthFee r w m+5600*capacityN u.n+(Raw.birth old a).length*price ∧
      ReadyFile D l ∧ TripleTable D V' M' l r w K ∧ Ledger D sc u a V' M' dec l [] ∧
      Intact V M m V' M' ∧ Residue old H D ∧
      Fixed sc u z old buf V' M' dec l base D.main ∧ Archived D.main z base (capacityN u.n+1) ∧
      Pool D sc u old a V' M' dec l (capacityN u.n) d (activeID H.main):=by
  obtain ⟨D,q,V',M',e,c,r,t,log,keep,s⟩:=native (C:=C) (I:=I)
    front tail pc en input big tr step nreg a₀ st bank record.1 src focus cover photo.toArchive
    (directory en record ar mark) cur.pin model top ix live cfg dig hit flag tab pair room space
  have le:m≤m+(Stamp.added old bill).toNat+2*(Raw.birth old a).length:=by omega
  exact ⟨D,q,V',M',e,c,r,t,log,keep,s,s.fixed cfg.space keep le record,s.archive cfg.space ar,
    recover s cfg.space keep le src photo cur live focus mark⟩

#print axioms registered
end Rise
end Account
end Bias
end WordRAM.Native

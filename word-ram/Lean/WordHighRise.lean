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



open Pay.Cycle (freshCode freshBill freshCount freshRun liftFocus)

def rollAt (pc:Nat):List Code:=cycleAt pc++freshCode 19 (pc+125)
theorem rollLength (pc:Nat):(rollAt pc).length=189:=by
  rw [rollAt,List.length_append,length,Pay.Cycle.freshLen]

def rollCost (z old a:Sheet F P) (N r w limit price m:Nat):=
  149+birthFee r w m+5600*N+(Raw.birth old a).length*price+
    freshBill z old a N r w limit

def rolls (z old a:Sheet F P) (bill:Bill) (N m:Nat):=
  m+(Stamp.added old bill).toNat+2*(Raw.birth old a).length+freshCount z old a N

structure Anchors (H D:File b):Prop where
  other:∀p,Small b p→p≠13→∀j k,get D.main .gram p j k=get H.main .gram p j k
  fixed:∀k,Small b k→get D.main .gram 13 0 k=get H.main .gram 13 0 k

theorem retain {J:File b} {jobs pairs:Nat→Bool}
    (s:Residue old H J) (sm:Small b 66)
    (both:∃h,Pay.Cycle.Untouched J.main h jobs 0 ∧ Pay.Cycle.Untouched h D.main pairs 3):
    Anchors H D:=by
  obtain ⟨h,f,g⟩:=both
  constructor
  · intro p sp ne i j
    rw [g.plane _ sp ne,f.plane _ sp ne]
    have z:=s.other p sp ne (idx b i).val (idx b i).isLt (idx b j).val (idx b j).isLt
    unfold get at z
    rwa [show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt),
      show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] at z
  intro k sk
  have sc:=sm.down (show 13≤66 by decide)
  rw [g.keep _ sc _ small_zero _ sk (by intro _ _ i e;omega),
    f.keep _ sc _ small_zero _ sk (by intro _ _ i e;omega)]
  exact s.high _ small_zero _ sk (.inl rfl)

theorem renewedAt (front tail:List Code) (pc:Small b (front.length+188))
    (en:Enabled T sc u old) (input:WordSize.Axis.Integers sc u W) (big:3*maxPrice u W≤K)
    (tr:Debit rd G a E bill) (step:rd.step=some a)
    (nreg:Probe.index σ 19=capacityN u.n)
    (past:Enabled T sc u z) (st:Raw.Stable z.book old)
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
    (room:Room b w K r limit price) (cap:Small b (capacityN u.n+1))
    (pos:0<base) (space:m+1+2*(Raw.birth old a).length+2*(Raw.changed old a).length≤limit):
    let L:=rolls z old a bill (capacityN u.n) m
    ∃D q V' M',Run C I (front++rollAt front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+189))) q ∧
      q≤rollCost z old a (capacityN u.n) r w limit price m ∧
      ReadyFile D L ∧ TripleTable D V' M' L r w K ∧ Ledger D sc u a V' M' dec L [] ∧
      Intact V M m V' M' ∧ Anchors H D ∧
      Fixed sc u z a buf V' M' dec L base D.main ∧ Archived D.main z base (capacityN u.n+1) ∧
      Focused sc u a V' M' dec L d ∧ get D.main .gram 13 0 1=d:=by
  let l:=m+(Stamp.added old bill).toNat+2*(Raw.birth old a).length
  have le:m≤l:=by unfold l;omega
  let front':=front++cycleAt front.length
  have size:front'.length=front.length+125:=by unfold front';rw [List.length_append,length]
  obtain ⟨J,q,V₁,M₁,t,c,rdy,tb,log,ext,res,h,arc,pool⟩:=registered (C:=C) (I:=I)
    front (freshCode 19 (front.length+125)++tail) (pc.down (by omega)) en input (by omega)
    tr step nreg past.reached.authorized.1 st bank record src focus cover photo ar mark cur model
    top ix live cfg dig hit flag tab pair room (by omega)
  have free:l+freshCount z old a (capacityN u.n)≤limit:=by
    have:=Pay.Cycle.freshLe z old a (capacityN u.n)
    unfold l;have:=(Stamp.added old bill).toNat_le;omega
  have new:=en.move step
  obtain ⟨D,bill',V',M',g,lim,tb',p,ok,arc',same,msg⟩:=freshRun (C:=C) (I:=I) tr en new past input big
    bank cover arc pos pool h (Packed.high en.legal en.reached).2 (Packed.high new.legal new.reached).2
    pair room.full room.cap tb nreg cap cfg.space rdy.hit free front' tail (pc.down (by omega))
  have v:=retain res cfg.space msg
  have u₀:l≤rolls z old a bill (capacityN u.n) m:=Nat.le_add_right _ _
  have data:=ext.trans le same
  have ledger:=afterFresh tr.after cfg.space log same u₀ ok msg
  rw [size] at g
  simp only [rollAt,front',List.append_assoc] at t g ⊢
  exact ⟨D,_,V',M',t.append g,Nat.add_le_add c lim,⟨p.dst,p.blk,p.dig,p.fixed⟩,tb',ledger,
    data,v,ok,arc',liftFocus data (le.trans u₀) focus,(v.fixed 1 (cfg.space.down (by decide))).trans mark⟩
#print axioms renewedAt
end Rise
end Account
end Bias
end WordRAM.Native

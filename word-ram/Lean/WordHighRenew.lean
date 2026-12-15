import WordHighRooted
import WordHighBilling
import WordFieldBirthTariff
import WordGiftSnapshot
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



namespace Bias.Pay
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


open WordRelative.Signed (rawSource)
open Low32.Salary (amount cent formula)
variable {a₁:Sheet F P}



open Low32 (Const)
open Low32.Chrono (tracks)
open Low32.Chrono.Tint (number Reads load)
open Low32.Chrono.Relay (Live)
open Low32.Chrono.Tint.Photo (Archive shows)
open Low32.Ingest (bit dir)
open Account.Rise (see cursor seeRead prior readSame shown)
open WordWide (lit)
variable {N : Nat} {ρ:Env b} {h₀:Mem b}

open Low32.Chrono.Tint (iteE andE notE)
open Low32.Chrono (Present)
open Low32.Chrono.Tint.Photo (Taken)
open Raw.Affine (boss)
open Account.Rise (waiting same)
variable {final:Bool} {old now:Sheet F P}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open Low32.Chrono.Tint.Station (access)
open Low32.Chrono.Double (read)

variable {V':Store} {M':Nat→Int} {J:File b} {l:Nat} {A:Nat→Nat}

namespace Cycle
open WordBootGate (captureAt)
open WordBootAuxCPU (jumpAt)
open Probe (index)
open Centers (Intact)
variable {op:Expr} {body:List Code} {pc dest header fee:Nat}


variable {Q:Inv b} {work:Nat→Bool} {L:Nat}



variable {start slot:Nat} {h₁:Mem b} {Y:Target} {V₀:Store} {M₀:Nat→Int}

variable {base:Nat} {initial:Sheet F P} {buf:Nat→Nat→Int}
open Centers (Bank Archived Offset)

open WordBootWeightInit (litAt)
variable {begin_:Bool} {tag ctr:Nat→Nat}

open PortBill (physical)
open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (History Standing digits)
open FieldCPU.Gift.Restore (highWidth highRows Pads Registers)
open Low32.Salary.Roster.Journal (Placed)
open Low32.Chrono (Index)
open Low32.Chrono.Tint.Marker (Stored)
open Virtual.Feed (actualCurrent validDigits)
open Reentry (ReadyFile)
variable {headerIx:Nat}


open Consult.Track.Flow (arc target stays)
open Consult.Track.Flow.Grow (stillIdle)
open Bias.Account (Ledger)
open Bias.Account.Seeds (Kept)
open WordOrbit.Raw (Stable LowBank)
open Virtual.Feed (stand)
variable {z:Sheet F P} {u₁:PortLedger.Record}

open Account.Rise (Anchors renewedAt rolls rollCost rollAt)
open Consult.Track.Flow.Grow (preserveFlags)
variable {prior:Ready sc u old} {price:Nat}

def addRows (old a:Sheet F P):=1+2*(Raw.birth old a).length+2*(Raw.changed old a).length

def refreshFee (u:Input F P) (e:Sheet F P×Sheet F P):=
  Account.Rise.perEvent u e+
    (200000*grand u+2*(Raw.changed e.1 e.2).length*Spend.single (grand u))

theorem Rooted.refresh (front tail:List Code) (pc:Small b (front.length+188))
    (en:Enabled T sc u old) (input:WordSize.Axis.Integers sc u W) (big:3*maxPrice u W≤K)
    (tr:Debit prior G a E bill) (step:prior.step=some a)
    (nreg:Probe.index σ 19=physical u.n)
    (root:Rooted T sc u old V M m H)
    (src:Ledger H sc u old V M (digits u) m [])
    (focus:Focused sc u a V M (digits u) m d)
    (photo:Taken H.main old (physical u.n)) (mark:get H.main .gram 13 0 1=d)
    (live:Present H.main (physical u.n) (axes a)) (marks:Stored H.main a.line)
    (flags:Flags H.main (physical u.n) a.line.desk)
    (top:Placed H.main a) (ix:Index H.main (physical u.n) a.book)
    (cfg:Const H.env) (dig:atReg H.env .dig 0) (hit:atReg H.env .hit m)
    (flag:atReg H.env .blk (Stamp.added old bill).toNat)
    (tab:TripleTable H V M m (highRows u) (highWidth u) K)
    (pair:RoomFor b 2 1 K (highWidth u) 1 1)
    (room:Account.Rise.Room b (highWidth u) K (highRows u) (2000*grand u+10)
      (Account.Rise.priceAt u))
    (space:m+addRows old a≤2000*grand u+10):
    let N:=physical u.n
    ∃D q V' M' l,Run C I (front++rollAt front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+189))) q ∧
      q≤refreshFee u (old,a) ∧ m≤l ∧ l≤m+addRows old a ∧
      ReadyFile D l ∧ TripleTable D V' M' l (highRows u) (highWidth u) K ∧
      Rooted T sc u a V' M' l D ∧ Standing D sc u a V' M' l d ∧
      Consult.Cross.Light D sc u a V' M' l (highRows u) (highWidth u) K
        (donor D.main d) (labelAtRow D.main 0) ∧
      Flags D.main N a.line.desk ∧ Present D.main N (axes a) ∧ Stored D.main a.line ∧
      Intact V M m V' M' ∧ Anchors H D:=by
  obtain ⟨z,buf,base,past,st,bank,pos,fix,arch⟩:=root
  have new:=en.move step
  have cur:=actualCurrent new flags live marks
  have ⟨gz,_,sz⟩:=WordAudit.sizes en.legal
  have cap:Small b (physical u.n+1):=room.cap.down (by omega)
  unfold addRows at space
  obtain ⟨D,q,V',M',t,c,rf,tb,log,e,k,f,g,h,p⟩:=renewedAt (C:=C) (I:=I) front tail pc en input
    big tr step nreg past st bank fix src focus (validDigits u) photo arch mark cur flags.role top ix flags.active
    cfg dig hit flag tab pair room cap pos (by omega)
  let l:=rolls z old a bill (physical u.n) m
  have rt:Rooted T sc u a V' M' l D:=⟨z,buf,base,past,st.advanceStep tr,bank,pos,f,g⟩
  have ready:=rt.standing new log h p
  have v:=k.other 8 (cfg.space.down (by decide)) (by decide)
  have on:=k.other 14 (cfg.space.down (by decide)) (by decide)
  have keys:Placed D.main a:=
    ⟨fun _ u=>(on _ _).trans (top.left _ u),fun _ u=>(on _ _).trans (top.right _ u),
      fun _ u=>(on _ _).trans (top.keys _ u),
      (k.other 5 (cfg.space.down (by decide)) (by decide) _ _).trans top.count⟩
  have a₂:=k.other 2 (cfg.space.down (by decide)) (by decide)
  have a₇:=k.other 7 (cfg.space.down (by decide)) (by decide)
  have view:Index D.main (physical u.n) a.book:=
    ⟨fun _ u=>(a₂ _ _).trans (ix.first _ u),fun _ u=>(a₂ _ _).trans (ix.last _ u),
      fun _ u _ j=>(a₇ _ _).trans (ix.bits _ u _ j)⟩
  refine ⟨D,q,V',M',l,t,?_,?_,?_,rf,tb,rt,ready,
    Consult.Cross.Light.ofLedger tb ready keys view,
    preserveFlags flags (fun _ _ _=>v _),fun i mi=>(v _ _).trans (live i mi),
    fun i mi=>(v _ _).trans (marks i mi),e,k⟩
  · exact c.trans (Nat.add_le_add (Account.Rise.event en.legal (by omega))
      (Spend.onChange gz (Nat.le_refl _) sz z old a))
  · unfold l rolls;omega
  have lim:=freshLe z old a (physical u.n)
  have h:=(Stamp.added old bill).toNat_le
  unfold addRows l rolls;omega

#print axioms Rooted.refresh
end Cycle
end Bias.Pay
end WordRAM.Native

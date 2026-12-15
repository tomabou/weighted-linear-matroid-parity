import WordHighServe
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


theorem fixedOfHistory (hist:History H sc u a V M m d):
    ∃initial buf base,Fixed sc u initial a buf V M (digits u) m base H.main:=by
  obtain ⟨z,b,base,x,y,_,_,_,s,g⟩:=hist.prior
  refine ⟨z,b,base,⟨s.fixed,?_,?_⟩,?_,?_⟩
  · intro i mi idle;rw [assignedAt (g.price i mi idle)];exact s.raw i mi idle
  · intro i mi idle k mk eq;rw [assignedAt (g.paired i mi idle ⟨_,mk,eq⟩)]
    exact s.group i mi idle k mk eq
  · intro i mi idle;have e:=g.price i mi idle;rw [assignedAt e];exact e
  intro i mi idle k;have e:=g.paired i mi idle k;rw [assignedAt e];exact e

theorem closePool (en:Enabled T sc u a) (hist:History H sc u a V M m d)
    (flags:Flags H.main (physical u.n) a.line.desk)
    (live:Present H.main (physical u.n) (axes a)) (marks:Stored H.main a.line):
    Pool H sc u a a V M (digits u) m (physical u.n) d (labelAtRow H.main 1):=by
  refine ⟨hist.photo,actualCurrent en flags live marks,flags.active,?_,hist.focus,?_,?_⟩
  · intro i plus
    obtain ⟨j,e,v⟩:=(hist.ledger.send i plus (by simp)).1
    rw [assignedAt e];exact v
  · intro i plus
    obtain ⟨j,e,v⟩:=(hist.ledger.send i plus (by simp)).1
    rw [assignedAt e];exact e
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩:=hist.prior
  exact q.focus

theorem location (h:Focused sc u a V M (digits u) m d):
    Resident sc (Ground u) V M (digits u) m d (WordClockMin.o a):=by
  obtain ⟨q,g,f,p⟩:=h.value
  refine ⟨h.live,g.main,q,g.aux,?_,f⟩
  intro j;have:=center a.line.desk.shelf.B j;have:=p j;omega

/-- The restart entry consumes sender and origin only. No opposite price
or idle calendar is materialized by this suffix. -/
def donor (h:Mem b) (d:Nat):Consult.Roster.Slots:=
  ⟨labelAtRow h 1,d,fun _=>0,0,fun _=>0,fun _ _=>0,fun _=>0⟩

theorem settled (en:Enabled T sc u a) (hist:History H sc u a V M m d)
    (flags:Flags H.main (physical u.n) a.line.desk)
    (live:Present H.main (physical u.n) (axes a)) (marks:Stored H.main a.line)
    (top:Placed H.main a) (ix:Index H.main (physical u.n) a.book)
    (wt:WordSize.Axis.Integers sc u W) (fit:maxPrice u W≤K)
    (room:RoomFor b 2 1 K (highWidth u) 1 1) (sm:Small b L)
    (tb:TripleTable H V M m (highRows u) (highWidth u) K) (len:index σ headerIx=physical u.n)
    (cap:Small b (physical u.n+1)) (space:Small b 66) (hit:atReg H.env .hit m)
    (free:m+closeCount a (physical u.n)≤L)
    (front tail:List Code) (pc:Small b (front.length+30)):
    let N:=physical u.n;let n:=m+closeCount a N
    ∃D q V' M',Run C I (front++rawCode true headerIx front.length++tail)
      (atPC σ H front.length) (.step (atPC σ D (front.length+31))) q ∧
      q≤rawBill true a a N (highRows u) (highWidth u) L ∧
      Pads D sc u a V' M' n (highRows u) (highWidth u) K (donor D.main d) (labelAtRow D.main 0) ∧
      ReadyFile D n ∧ Intact V M m V' M' ∧ Untouched H.main D.main (jobs true a a) 0:=by
  have pool:=closePool en hist flags live marks
  obtain ⟨z,buf,base,fix⟩:=fixedOfHistory hist
  obtain ⟨D,q,V',M',run,pay,tb',pub,raw,e,fr⟩:=closeRun (C:=C) (I:=I) en wt fit (validDigits u)
    pool fix (Packed.high en.legal en.reached).2 room sm tb len cap space hit free front tail pc
  have p:=exportPool (D:=D) pool e (Nat.le_add_right _ (closeCount a (physical u.n))) fr space (by decide)
  have k:=fr.plane 14 (space.down (by decide)) (by decide)
  have s:=fr.plane 5 (space.down (by decide)) (by decide)
  have x:=fr.plane 2 (space.down (by decide)) (by decide)
  have y:=fr.plane 7 (space.down (by decide)) (by decide)
  refine ⟨D,q,V',M',run,pay,⟨tb',⟨location p.origin,?_⟩,p.pin,fun i mi=>(raw i mi).1,
    fun i mi=>(raw i mi).2.toResident,?_,?_⟩,⟨pub.dst,pub.blk,pub.dig,pub.fixed⟩,e,fr⟩
  · intro i
    change Resident sc (Ground u) V' M' (digits u) _ (labelAtRow D.main 1 i.val) (Raw.offset a i.val)
    rw [assignedAt (p.sig i.val i.property)]
    exact (p.sender _ i.property).toResident
  · exact ⟨fun j mj=>(k _ _).trans (top.left _ mj),fun j mj=>(k _ _).trans (top.right _ mj),
      fun j mj=>(k _ _).trans (top.keys _ mj),(s _ _).trans top.count⟩
  exact ⟨fun j mj=>(x _ _).trans (ix.first _ mj),fun j mj=>(x _ _).trans (ix.last _ mj),
    fun j mj i mi=>(y _ _).trans (ix.bits j mj i mi)⟩

#print axioms settled
end Cycle
end Bias.Pay
end WordRAM.Native

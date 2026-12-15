import WordHighSettle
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


open Virtual.Feed (historyKept)
def headCode : List Code:=[.lit .labels 1,.lit .scale (-1),
    .compute false .hit (.load .gram (lit 13) .zero (lit 5))]

def tailCode (headerIx pc:Nat) := headCode++rawCode true headerIx (pc+3)

theorem tailLength (headerIx pc:Nat):(tailCode headerIx pc).length=34:=by
  rw [tailCode,List.length_append,rawLen]
  rfl

theorem headRun (front tail:List Code) (pc:Small b (front.length+2))
    (hist:History H sc u a V M m d)
    (tb:TripleTable H V M m r w K) (space:Small b 66):
    ∃B,Run C I (front++headCode++tail) (atPC σ H front.length)
      (.step (atPC σ B (front.length+3))) 44 ∧
      TripleTable B V M m r w K ∧ atReg B.env .hit m ∧ B.main=H.main:=by
  let J:=save H .labels 1
  let G:=save J .scale (-1)
  have ent (j:Nat) (hj:j<3):=WordBootCell.embedded front headCode tail j hj
  have one:Fits b 1:=space.down (by decide)
  have neg:Fits b (-1):=space.down (by decide)
  have t₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels) (pc:=front.length)
    (pc.down (by omega)) (ent 0 (by decide)) one
  have t₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=J) (dst:=.scale) (pc:=front.length+1)
    (pc.down (by omega)) (ent 1 (by decide)) neg
  have cfg:Const G.env:=⟨ownEnv H .labels one,ownEnv J .scale neg,space⟩
  have layer:Eval G.main G.env (.load .gram (lit 13) .zero (lit 5)) m 40:=by
    rw [←hist.head]
    exact .load (cfg.literal _ (by decide)) .zero (cfg.literal _ (by decide))
  have fits:Fits b m:=by rw [←hist.head];exact Subtype.property _
  have t₂:=compAt (C:=C) (I:=I) (σ:=σ) (H:=G) (r:=.hit) pc (ent 2 (by decide)) layer fits
  exact ⟨save G .hit m,.more t₀ (.more t₁ (.one t₂)),
    ⟨tb.br,tb.bw,tb.aux,tb.main,tb.norm,tb.size⟩,ownEnv G .hit fits,rfl⟩

theorem finish (en:Enabled T sc u a) (hist:History H sc u a V M m d)
    (flags:Flags H.main (physical u.n) a.line.desk)
    (live:Present H.main (physical u.n) (axes a)) (marks:Stored H.main a.line)
    (top:Placed H.main a) (ix:Index H.main (physical u.n) a.book)
    (wt:WordSize.Axis.Integers sc u W) (fit:maxPrice u W≤K)
    (room:RoomFor b 2 1 K (highWidth u) 1 1) (sm:Small b L)
    (tb:TripleTable H V M m (highRows u) (highWidth u) K) (len:index σ headerIx=physical u.n)
    (cap:Small b (physical u.n+1)) (space:Small b 66)
    (free:m+closeCount a (physical u.n)≤L)
    (front tail:List Code) (pc:Small b (front.length+33)):
    let N:=physical u.n;let n:=m+closeCount a N
    ∃D q V' M',Run C I (front++tailCode headerIx front.length++tail)
      (atPC σ H front.length) (.step (atPC σ D (front.length+34))) q ∧
      q≤44+rawBill true a a N (highRows u) (highWidth u) L ∧
      Pads D sc u a V' M' n (highRows u) (highWidth u) K (donor D.main d) (labelAtRow D.main 0) ∧
      ReadyFile D n ∧ Intact V M m V' M' ∧ Untouched H.main D.main (jobs true a a) 0:=by
  obtain ⟨B,t,tb',hit,eq⟩:=headRun (C:=C) (I:=I) (σ:=σ) front
    (rawCode true headerIx (front.length+3)++tail) (pc.down (by omega)) hist tb space
  have hist':History B sc u a V M m d:=historyKept hist space (by rw [eq];intro;intros;rfl)
  let more:=front++headCode
  have e:more.length=front.length+3:=by unfold more;rw [List.length_append];rfl
  obtain ⟨D,q,V',M',g,cost,pads,rf,ext,fr⟩:=settled (C:=C) (I:=I) en hist'
    (by rw [eq];exact flags) (by rw [eq];exact live) (by rw [eq];exact marks)
    (by rw [eq];exact top) (by rw [eq];exact ix) wt fit room sm tb' len cap space hit free
    more tail (pc.down (by omega))
  rw [eq] at fr
  rw [e] at g
  simp only [more,tailCode,List.append_assoc] at t g ⊢
  exact ⟨D,_,V',M',t.append g,Nat.add_le_add_left cost _,pads,rf,ext,fr⟩
#print axioms finish
end Cycle
end Bias.Pay
end WordRAM.Native

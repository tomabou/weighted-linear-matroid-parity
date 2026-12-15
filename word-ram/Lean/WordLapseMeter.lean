import WordPulseReceipt
import WordReleaseFlags


namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)

open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}

open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Track.Flow.Grow (Across)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}
variable {y last:Sheet F P} {s:Machine b f}

open Consult.Track.Flow (Woke Hot awakenAt wakeAt wakeLen awakeFee returnToLoop wakeSwap)
open RollCode (setI)
open Bias.Pay.Cycle (refreshFee addRows)
variable {D₁ E₅:PortLedger.Record} {ok:Ready sc u x}

open Consult.Track.Flow.Fuse.Stage (flushUnit guardPrice flatPrice unitCap wordCap fees)
open WordRelative (Safe)
open WordOrbit.Address (charge)
open Bias.Pay.Cycle (closeCount)
variable {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}
  {now:Sheet F P} {ready:Ready sc u y} {D₂:PortLedger.Record}
  {bs:List Bill} {ts:List (WordAudit.Tick F P)} {card:Invoice F P} {cap:Nat}
  {extra:Invoice F P → Nat} {t:Machine b f} {v v₁:Nat}


open WordBootAuxCPU (jumpAt)
variable {buf:FiveStore.Store F} {newName:Nat→Nat} {V':Store} {M':Nat→Int}
  {limit newTop l:Nat}

namespace High
variable {baseHi reserve service:Nat} {bank:Sheet F P→Nat}

open WordAudit.Schur (ReadFrame)

open WordRAM.Native.Low32.Salary.Roster.Journal (Placed)
open Bias.Pay.Cycle (ArchiveFrame)
open Centers (Intact)
open WordClockMin (role)
open WordRAM.FieldCPU.Repair.Reseat (notClock)
variable {bill:Bill} {β₁:ParityPrice.Lex P}
variable {h₀ h₁ h₂:Mem b} {v₀:ParityPrice.Lex P}

namespace Lapse
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Consult.Track.Flow.Fuse
open WordWide (lit)
open Bias.Account (Ledger)
open WordAudit.Schur (Certified)
open Chrono.Tint (eq Reads)
open WordOrbit.Stamp (added)
variable {g₁:Stamp.Birth F P} {paid:Bool} {oldCount:Nat}


/-- A hot release can reuse key zero.  Detect it by comparing *lengths*,
never by testing a slot number. -/
theorem lengthBit (tr:Debit ok D₁ y D₂ bill) (loss:Stamp.Snapshot.loss x bill=some i):
    decide (x.book.cs.length=y.book.cs.length)=added x bill:=by
  obtain ⟨gate,patch,v,flag,_⟩:=Stamp.canonical tr
  rw [loss] at patch v
  have old:=v.1 _ rfl
  have lt:0<x.book.cs.length:=List.length_pos_of_mem old
  have e:=List.length_erase_of_mem old
  rw [patch.order,Stamp.rest,Stamp.next,←flag]
  cases g:gate.isSome
  · simp only [Bool.false_eq_true,ite_false,decide_eq_false_iff_not];omega
  simp only [ite_true,List.length_cons,decide_eq_true_eq];omega

def oldCountE : Expr:=.load .gram (lit 27) (lit 31) .zero
def newCountE : Expr:=.load .gram (lit 5) .zero (lit 9)
def activeE : Expr:=Tint.eq oldCountE newCountE
def priceE : Expr:=.add (.load .gram (lit 13) .zero (.reg .labels)) (.reg .labels)
def update : Cmd:=Counter.set 6 (.add Counter.at6 (.add (.reg .blk) (.reg .blk)))
def meter : List Code:=[.compute false .blk activeE,.execute false update,
  .compute false .hit priceE,.lit .dig 0]

def freshTop (x:Sheet F P) (bill:Bill) (top:Nat) :=top+2*(added x bill).toNat
def painted (H:File b) (q:Bool) (top:Nat):File b:=
  {save H .blk q.toNat with main:=Counter.nextAt H.main (top+2*q.toNat)}
def stampFile (H:File b) (q:Bool) (top m:Nat):File b:=
  save (save (painted H q top) .hit (m+1:Nat)) .dig 0

theorem infer (co:Const H.env) (left:get H.main .gram 27 31 0=i)
    (right:get H.main .gram 5 0 9=j):
    ∃d,Eval H.main H.env activeE ((decide (i=j)).toNat:Nat) d ∧ d≤175:=by
  have si:Small b i:=by have f:Fits b i:=by rw [←left];exact Subtype.property _
                        exact f
  have sj:Small b j:=by have f:Fits b j:=by rw [←right];exact Subtype.property _
                        exact f
  have a:Reads H.main H.env oldCountE i:=by
    rw [←left];refine .raw (.load (co.literal _ (by decide)) (co.literal _ (by decide)) .zero) (by decide)
  have v:Reads H.main H.env newCountE j:=by
    rw [←right];refine .raw (.load (co.literal _ (by decide)) .zero (co.literal _ (by decide))) (by decide)
  obtain ⟨d,r,t⟩:=Reads.equal co a v si sj
  have e:Ingest.bit (decide (i=j))=((decide (i=j)).toNat:Nat):=by cases decide (i=j)<;>rfl
  rw [e] at r
  exact ⟨d,r,Nat.le_trans t (by decide)⟩

theorem paint (co:Const H.env) (n:get H.main .gram 13 0 6=top)
    (sm:Small b (top+2*paid.toNat)) (pos:Small b p)
    (loc:prog.getD p (.ordinary .abort)=.execute false update):
    Native.Tick C I prog (atPC σ (save H .blk paid.toNat) p)
      (.step (atPC σ (painted H paid top) (p+1))) 89:=by
  have fit:Small b paid.toNat:=co.space.down (by cases paid<;>decide)
  let E:=save H .blk paid.toNat
  have c:Const E.env:=⟨co.one,co.neg,co.space⟩
  have blk:atReg E.env .blk paid.toNat:=ownEnv H .blk (nat_fits fit)
  have cash:Eval E.main E.env Counter.at6 top 42:=by
    rw [←n]
    exact .load (c.literal _ (by decide)) .zero (c.literal _ (by decide))
  have value:Eval E.main E.env (.add Counter.at6 (.add (.reg .blk) (.reg .blk)))
      (top+2*paid.toNat:Nat) 46:=by
    rw [show (↑(top+2*paid.toNat:Nat):Int)=top+((paid.toNat:Int)+paid.toNat) by omega]
    exact .add cash (.add (var_read blk) (var_read blk)
      (by unfold Fits;unfold WordRAM.Small at sm;omega))
      (by unfold Fits;unfold WordRAM.Small at sm;omega)
  have put:Exec E.main E.env update (painted H paid top).main 88:=
    .store (c.literal _ (by decide)) .zero (c.literal _ (by decide)) value
  exact Salary.Gather.putMem pos loc put

theorem painted.same (_co:Const H.env) (top:Nat) (paid:Bool) :
    let Y:=Counter.nextAt H.main (top+2*paid.toNat)
    (∀p,Small b p→p≠13→∀i j,get Y .gram p i j=get H.main .gram p i j) ∧
    (∀j,Small b j→j≠6→∀i,get Y .gram 13 i j=get H.main .gram 13 i j) ∧
    Y .digit=H.main .digit:=by
  intro Y
  refine ⟨?_,?_,?_⟩
  · intro p sp ne i j
    unfold Y Counter.nextAt Counter.replaceAt WordRAM.get WordRAM.put
    simp [idx_eq sp,ne]
  · intro j sj ne i
    unfold Y Counter.nextAt Counter.replaceAt WordRAM.get WordRAM.put
    simp [idx_eq sj,ne]
  funext i j k;unfold Y Counter.nextAt Counter.replaceAt WordRAM.put;simp

theorem activate
    (tr:Debit ok D₁ y D₂ bill) (loss:Stamp.Snapshot.loss x bill=some i)
    (co:Const H.env) (topAt:get H.main .gram 13 0 6=top)
    (old:get H.main .gram 27 31 0=x.book.cs.length)
    (new:get H.main .gram 5 0 9=y.book.cs.length)
    (origin:get H.main .gram 13 0 1=m)
    (sm:Small b (freshTop x bill top)) (fit:Small b (m+1))
    (loc:Lines b p meter prog):
    let Y:=stampFile H (added x bill) top m
    ∃d,Run C I prog (atPC σ H p) (.step (atPC σ Y (p+4))) d ∧ d≤301 ∧
      atReg Y.env .hit (m+1:Nat) ∧ atReg Y.env .dig 0 ∧
      atReg Y.env .blk (added x bill).toNat ∧ Const Y.env ∧
      get Y.main .gram 13 0 6=freshTop x bill top:=by
  intro Y
  have cap:Small b (p+4):=loc.cap
  obtain ⟨r,e,le⟩:=infer co old new
  rw [lengthBit tr loss] at e
  let bit:=(added x bill).toNat
  have size:Small b bit:=co.space.down (by unfold bit;cases added x bill<;>decide)
  have t₀:=compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=.blk)
    (cap.down (show p≤p+4 by omega)) (loc.line 0 (by decide)) e (nat_fits size)
  have t₁:=paint (C:=C) (I:=I) (σ:=σ) (paid:=added x bill) co topAt sm
    (cap.down (show p+1≤p+4 by omega)) (loc.line 1 (by decide))
  let G:=painted H (added x bill) top
  have g:Const G.env:=⟨co.one,co.neg,co.space⟩
  have addr:get G.main .gram 13 0 1=m:=
    ((painted.same co top (added x bill)).2.1 1 (co.space.down (by decide)) (by decide) 0).trans origin
  have ptr:Eval G.main G.env (.load .gram (lit 13) .zero (.reg .labels)) m 30:=by
    rw [←addr];exact .load (g.literal _ (by decide)) .zero (var_read g.one)
  have price:Eval G.main G.env priceE (m+1:Nat) 32:=by
    rw [Int.natCast_add];exact .add ptr (var_read g.one) (by simpa using nat_fits fit)
  have t₂:=compAt (C:=C) (I:=I) (σ:=σ) (H:=G) (r:=.hit)
    (cap.down (show p+2≤p+4 by omega)) (loc.line 2 (by decide)) price (nat_fits fit)
  let E:=save G .hit (m+1:Nat)
  have t₃:=litAt (C:=C) (I:=I) (σ:=σ) (H:=E) (dst:=.dig)
    (cap.down (show p+3≤p+4 by omega)) (loc.line 3 (by decide)) (z:=0) (co.space.down (by decide))
  refine ⟨_,.more t₀ (.more t₁ (.more t₂ (.one t₃))),by omega,
    ownEnv G .hit (nat_fits fit),ownEnv E .dig (co.space.down (by decide)),
    ownEnv H .blk (nat_fits size),⟨co.one,co.neg,co.space⟩,?_⟩
  change get (Counter.nextAt H.main (freshTop x bill top)) .gram 13 0 6=_
  unfold Counter.nextAt Counter.replaceAt
  rw [read_put _ _ _ (co.space.down (by decide)) small_zero (co.space.down (by decide)) _ _ _
    (nat_fits sm)]
  rfl
#print axioms activate
end Lapse
end High
end WordAudit.Clock.Agenda.Send


namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)

open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}

open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Track.Flow.Grow (Across)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}
variable {y last:Sheet F P} {s:Machine b f}

open Consult.Track.Flow (Woke Hot awakenAt wakeAt wakeLen awakeFee returnToLoop wakeSwap)
open RollCode (setI)
open Bias.Pay.Cycle (refreshFee addRows)
variable {D₁ E₅:PortLedger.Record} {ok:Ready sc u x}

open Consult.Track.Flow.Fuse.Stage (flushUnit guardPrice flatPrice unitCap wordCap fees)
open WordRelative (Safe)
open WordOrbit.Address (charge)
open Bias.Pay.Cycle (closeCount)
variable {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}
  {now:Sheet F P} {ready:Ready sc u y} {D₂:PortLedger.Record}
  {bs:List Bill} {ts:List (WordAudit.Tick F P)} {card:Invoice F P} {cap:Nat}
  {extra:Invoice F P → Nat} {t:Machine b f} {v v₁:Nat}


open WordBootAuxCPU (jumpAt)
variable {buf:FiveStore.Store F} {newName:Nat→Nat} {V':Store} {M':Nat→Int}
  {limit newTop l:Nat}

namespace High
variable {baseHi reserve service:Nat} {bank:Sheet F P→Nat}

open WordAudit.Schur (ReadFrame)

open WordRAM.Native.Low32.Salary.Roster.Journal (Placed)
open Bias.Pay.Cycle (ArchiveFrame)
open Centers (Intact)
open WordClockMin (role)
open WordRAM.FieldCPU.Repair.Reseat (notClock)
variable {bill:Bill} {β₁:ParityPrice.Lex P}
variable {h₀ h₁ h₂:Mem b} {v₀:ParityPrice.Lex P}

namespace Lapse
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Consult.Track.Flow.Fuse
open WordWide (lit)
open Bias.Account (Ledger)
open WordAudit.Schur (Certified)
open Chrono.Tint (eq Reads)
open WordOrbit.Stamp (added)
variable {g₁:Stamp.Birth F P} {paid:Bool} {oldCount:Nat}


open Bias.Account.Rise (rollAt rollLength)
open Chrono.Tint.Photo (Taken)
local notation "nn" => physical (ParityCode.Input.n u)
def thaw (p dest:Nat) : List Code:=meter++(rollAt (p+4)++[.ordinary (.jump dest)])
theorem thawLength (p dest:Nat):(thaw p dest).length=194:=by
  rw [thaw,List.length_append,List.length_append,rollLength];rfl

/-- Receipts *before* the signed refresh. The labels and sender photo still
belong to x; the structural journal and all flags already describe y. -/
structure Enrolled (tab:TensorBlocks.Table) (u:ParityCode.Input F P) (sc:Scalars P)
    (x y:Sheet F P) (V:Store) (M:Nat→Int) (m K top:Nat) (B:File b):Prop where
  root:Rooted tab sc u x V M (m+1) B
  ledger:Ledger B sc u x V M (digits u) (m+1) []
  photo:Taken B.main x (physical u.n)
  origin:get B.main .gram 13 0 1=m
  focus:Bias.Focused sc u y V M (digits u) (m+1) m
  prior:Numbers B.main x top
  old:get B.main .gram 27 31 0=x.book.cs.length
  table:TripleTable B V M (m+1) (highRows u) (highWidth u) K
  co:Const B.env
  flags:Flags B.main (physical u.n) y.line.desk
  pref:Present B.main (physical u.n) (axes y)
  marks:Marker.Stored B.main y.line
  order:Placed B.main y
  mask:Chrono.Index B.main (physical u.n) y.book
  hist:CopyMap.History B.main y.book (physical u.n)
  routes:Chrono.Record.Data B.main (physical u.n) y

def Cache (H B:File b):Prop:=
  (∀i j,Small b i→Small b j→(i≠0 ∨ j≠1)→get B.main .gram 13 i j=get H.main .gram 13 i j) ∧
  (∀i j,get B.main .gram 28 i j=get H.main .gram 28 i j)

theorem Cache.ofPulse (a:PulseFrame H.main B.main) (sm:Small b 66):Cache H B:=by
  refine ⟨fun i j si sj l=>a 13 i j (sm.down (by decide)) si sj (by decide)
    (by omega) (by unfold notClock;omega),?_⟩
  intro i j
  have e:=a 28 _ _ (sm.down (by decide)) (idx b i).isLt (idx b j).isLt (by decide) (by omega)
    (by unfold notClock;omega)
  unfold WordRAM.get at e
  rwa [show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt),
    show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] at e

theorem Cache.trans (a:Cache H B)
    (q:∀i j,get J.main .gram 13 i j=get B.main .gram 13 i j)
    (r:∀i j,get J.main .gram 28 i j=get B.main .gram 28 i j):
    Cache H J:=⟨fun _ _ u v e=>(q _ _).trans (a.1 _ _ u v e),fun _ _=>(r _ _).trans (a.2 _ _)⟩

theorem Cache.keep (a:Cache H B) (sm:Small b 66):ArchiveFrame H B:=by
  intro j hj i
  have e:=a.1 _ j (idx b i).isLt (sm.down (by omega)) (by omega)
  unfold WordRAM.get at e
  rwa [show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at e

theorem enroll
    (r:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (nums:Numbers H.main x top) (ext:Intact V M m V' M')
    (c:Certified J B nn x y i (highRows u) (highWidth u) g₁ paid)
    (frame:Cache H B) (origin:get B.main .gram 13 0 1=m)
    (focus:Bias.Focused sc u y V' M' (digits u) (m+1) m)
    (old:get B.main .gram 27 31 0=x.book.cs.length)
    (tab₁:TripleTable B V' M' (m+1) (highRows u) (highWidth u) K):
    Enrolled tab u sc x y V' M' m K top B:=by
  have sm:=c.const.space
  have sn:Small b nn:=r.post.dir.cap.down (by have:=r.post.dir.hi;omega)
  have lim:=(WordOrbit.Packed.high r.post.en.legal r.post.en.reached).2
  have q:=frame.2
  have a:=r.hist.photo
  have pin (d:Nat) (l:6≤d) (v:d≤8):=frame.1 0 d small_zero (sm.down (by omega)) (by omega)
  refine ⟨r.rooted.move (frame.keep sm) ext (Nat.le_succ m),
    r.hist.ledger.frame r.post.en.reached.authorized.1 (Nat.le_succ m) ext
      (fun i mi j hj=>frame.1 (i+1) j (sn.down (lim i mi)) (sm.down (by omega)) (by omega)),
    ⟨⟨fun i u=>(q _ _).trans (a.plus i u),fun i u=>(q _ _).trans (a.idle i u),
    fun i u=>(q _ _).trans (a.mark i u),fun i u j p e=>(q _ _).trans (a.prev _ u j p e)⟩,
    fun i u=>(q _ _).trans (a.present _ u)⟩,origin,focus,
    ⟨(pin 6 (by decide) (by decide)).trans nums.topAt,(pin 7 (by decide) (by decide)).trans nums.basis,
      (pin 8 (by decide) (by decide)).trans nums.reals⟩,old,tab₁,c.const,
    ⟨c.decor.rows,c.decor.live,c.gate,c.roles⟩,c.decor.present,c.decor.marks,c.decor.roster,c.decor.idx,
    c.decor.hist,c.routes⟩


theorem Enrolled.move
    (r:Enrolled tab u sc x y V M m K top H) (a:Keeps H B) (c:Const B.env):
    Enrolled tab u sc x y V M m K top B:=by
  have en:ArchiveFrame H B:=fun _ _ _=>by rw [a.main]
  have g:=r.table
  refine ⟨r.root.carry en,?_,by rw [a.main];exact r.photo,by rw [a.main];exact r.origin,r.focus,
    by rw [a.main];exact r.prior,by rw [a.main];exact r.old,
    ⟨by unfold atReg;rw [a.br];exact g.br,by unfold atReg;rw [a.bw];exact g.bw,
      by rw [a.aux];exact g.aux,by rw [a.main];exact g.main,g.norm,g.size⟩,c,
      by rw [a.main];exact r.flags,by rw [a.main];exact r.pref,by rw [a.main];exact r.marks,
      by rw [a.main];exact r.order,by rw [a.main];exact r.mask,by rw [a.main];exact r.hist,
      by rw [a.main];exact r.routes⟩
  constructor
  · intro i hi rest;unfold Bias.Account.Seen;rw [a.main];exact r.ledger.send i hi rest
  intro i mi;unfold Bias.Account.Seen;rw [a.main];exact r.ledger.price i mi

#print axioms enroll
end Lapse
end High
end WordAudit.Clock.Agenda.Send

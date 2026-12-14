import PortRefreshCircuit
import PortScrubPC
/-! The circuit uses only the index and field tapes, not the raw price
words. This transports a physical chart through a controlled price edit. -/
namespace PortRefresh
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}
open PortLaunch.Records (ptr Item)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
open PortRecordStart (Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortRole (Words bank bits)
variable {a : Desk F P} {cap : Option (Lex P)} {trees : Trees}
open PortClip (Encounter Offered)
variable {ys : List Nat}

theorem keepPrices (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (wide : 128≤header t) (same : ∀ i,i<10 ∨ 100≤i → y.index i=x.index i)
    (field : y.field=x.field) (res : y.result=x.result) :
    Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ := by
  let z := { y with value:=x.value }
  have stay : Protected t u R x z := ⟨fun _ l _ _=>same _ (by omega),
    fun _ _=>congrFun field _,fun _ _ _=>rfl,res⟩
  have b := PortRole.space h.arena wide
  have c := h.keep stay (fun i l _=>same _ (by unfold mark at l;omega))
  have mask : PortScanArena.Masked t u z y := ⟨Nat.le_refl _,fun _ _ _ _=>rfl,rfl⟩
  have dir : Owners u R y q := c.owners.copy (fun _ _ _=>rfl)
  exact ⟨mask.prepared c.prepared c.prepared.resident.buffer,
    mask.session c.session c.session.ready.space.dim,
    ⟨c.arena.above,c.arena.safe,c.arena.first,c.arena.last⟩,dir,c.tags,c.complete,c.zero,
    c.names,c.phase,c.linked⟩

theorem keepOffer (h : Offered t u R d S v s x r q k ys archive sc A rs E f w i j)
    (wide : 128≤header t) (same : ∀ i,i<10 ∨ 23<i → y.index i=x.index i)
    (field : y.field=x.field) (res : y.result=x.result) :
    Offered t u R d S v s y r q k ys archive sc A rs E f w i j := by
  let z := {y with value:=x.value}
  have stay : PortRole.CutSafe u.n R x z := ⟨⟨fun _ l _=>same _ (by omega),rfl,field,res⟩,
    fun _ l _=>same _ (.inr l)⟩
  have b := stay.offer wide h
  have c := b.collision
  have mask : PortScanArena.Masked t u z y := ⟨Nat.le_refl _,fun _ _ _ _=>rfl,rfl⟩
  exact ⟨⟨mask.prepared c.start c.start.resident.buffer,
    mask.session c.session c.session.ready.space.dim,c.meet,c.root,c.dir,c.valid,c.actual,c.same,
    c.pointer,c.zero⟩,⟨b.arms.directory.copy (fun _ _ _=>rfl),b.arms.painted,b.arms.root,
      b.arms.leader,b.arms.previous⟩,b.net,⟨b.arena.above,b.arena.safe,b.arena.first,b.arena.last⟩,
    b.tags,b.own,b.renew,b.room,b.gate⟩

#print axioms keepPrices
#print axioms keepOffer

end PortRefresh

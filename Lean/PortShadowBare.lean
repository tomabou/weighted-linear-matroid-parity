import PortShadowBirth
import PortAtlasPC
/-! A bare orbit has no hidden cuts: each issued key is covered by
an exposed mark. In a bare line the passive endpoint of a reached
pair is its actual entrance, hence its price is also cached. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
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
open PortRefresh (Plan Prices)
open PortDeadlineMerge (key)
variable {δ : Lex P}
open PortChart.Exit (Station reverseRole)
open ParityGuard (Role)
open ForestLine.Executable (Shelf)
variable {mark₀ : Nat→Option Nat}

theorem bareGate (h : Station sc u f w) (bare : ∀ k,f.mark k=none)
    (im : i∈f.desk.shelf.axes) (minus : f.desk.s.g.role i=.minus) :
    f.desk.s.candidate i=true := by
  have v := h.armed.ready.live
  obtain ⟨e,m,two⟩ := h.plain.tiny i im (bare _)
  have side := (two i im).mp rfl
  have along := h.escrow.whole e m
  have pair := h.plain.align e m (bare _)
  have opposite : ∃y,(y=e.1 ∨ y=e.2) ∧ f.desk.s.g.role y=.plus ∧
      f.desk.s.prev (f.desk.s.g.block y)≠none := by
    rcases pair with ⟨_,r,prev⟩|⟨_,l,r,_,_⟩
    · cases k : f.desk.s.g.role e.2 <;> rw [k] at r <;> simp only [reverseRole] at r
      · refine ⟨e.2,.inr rfl,k,?_⟩
        rw [←along]
        exact prev.resolve_right (by rw [r];decide)
      · grind
      · exact ⟨e.1,.inl rfl,r,prev.resolve_right (by rw [r];decide)⟩
    grind
  obtain ⟨y,ys,sy,notRoot⟩ := opposite
  obtain ⟨j,pr⟩ := Option.ne_none_iff_exists'.mp notRoot
  have live := v.receives sy pr
  have gate := v.book.entrance sy pr
  have eq : f.desk.s.g.block y=f.desk.s.g.block i := (two _ (v.live sy)).mpr ys
  have other := (two _ live.1.1).mp (live.2.1.trans eq)
  have neg := live.1.2.2
  have id : f.desk.s.gate (f.desk.s.g.block y)=i := by grind
  rw [←id]
  exact gate.1

theorem barePrices (h : Station sc u f w) (bare : ∀ k,f.mark k=none) :
    w.cs=[] ∧ f.desk.shelf.D=[] ∧ f.desk.shelf.E=[] ∧
    ∀i∈f.desk.shelf.axes,f.desk.s.g.h i=w.p i := by
  have er : w.cs=[] := by
    cases a : w.cs with
    | nil => rfl
    | cons k ks =>
      obtain ⟨d,yes⟩ := h.ports.cover k (by rw [a];exact List.mem_cons_self)
      rw [bare] at yes;contradiction
  have nil := h.escrow.layout
  have ds : w.ds=[] := by simp [Books.ds,er]
  have empty : f.desk.shelf.D=[] ∧ f.desk.shelf.E=[] := by
    rw [nil.1,nil.2,ds];exact ⟨rfl,rfl⟩
  refine ⟨er,empty.1,empty.2,?_⟩
  intro i im
  have price : f.desk.s.g.h i=ParityProgressWitness.height w.sets w.cs w.p w.q i := by
    cases r : f.desk.s.g.role i with
    | idle => exact h.escrow.passive _ im r
    | plus => exact h.escrow.ledger.prices i (h.armed.ready.live.book.candidate r)
    | minus => exact h.escrow.ledger.prices i (bareGate h bare im r)
  rw [price,er]
  change w.p i-0=w.p i
  grind only

#print axioms bareGate
#print axioms barePrices

end PortShadow

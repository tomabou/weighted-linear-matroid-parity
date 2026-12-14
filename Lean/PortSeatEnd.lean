import PortSeatAssignment
/-! Consume the real pack transaction, not preloaded aliases or proposed route choices. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortChart.Exit (reserve rack roster)
open PortChart.Exit.Reopen.Gauge.Heritage (nextRoutes selector)
open PortChart.Exit.Compact (address)
open PortGauge.Trim (Logged)
open PortGauge.Trim.Pack (Mappings Stamped forward)
open PortGauge.Reroll (control controlFloor)
open PortGauge.Trim.Yard (Fenced vault)
open PortGauge.Trim.Pack (Seal)
open PortGauge.Trim.Yard (vaultFee locate locateRun)
open FiveBound (width)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open PortChart.Exit.Compact (axis cut accounts routed chart Indexed)
open PortController (span)
open PortRefresh (Plan Prices)
open PortShadow (Signed)
open PortChart.Replay (many manyRun)
variable {G : Nat} {way : Bool}
open PortGauge.Trim.Pack (Numbered)
variable {s₀ : FiveStore.Store F} {d₀ : PortPivot.Bid}
variable {storage : Nat→Nat→List Nat}
open PortGauge.Trim.Pack (Finished)
open PortBatchArchive (Banks)
structure Recruited (sc : Scalars P) (t : Table) (u : Input F P) (q : PortPivot.Bid)
    (R : Nat) (h : Harvest F P) (p : Region) (routes : Nat→List Nat)
    (storage : Nat→Nat→List Nat) (x z : Ctrl F P) : Prop where
  trace : ∃y,Finished sc t u q R h p routes storage x y ∧ Rebound t u R p h routes y z
  held : Held z u.n R (goods u h)

theorem Recruited.seat (e : Recruited sc t u d₀ R h p₀ routes storage x z) :
    Seated t u R p₀ h routes z := by
  obtain ⟨_,_,a⟩:=e.trace
  exact a.toSeated

theorem Recruited.locked (e : Recruited sc t u d₀ R h p₀ routes storage x z) :
    Locked z u.n R (goods u h) (routed (span u) h routes) := ⟨e.seat.hooks,e.held⟩

theorem Recruited.jumpTo (e : Recruited sc t u d₀ R h p₀ routes storage x z) (pc : Nat) :
    Recruited sc t u d₀ R h p₀ routes storage x (jump z pc) := by
  obtain ⟨y,g,f⟩:=e.trace
  exact ⟨⟨y,g,⟨⟨f.plan.relocated (fun _ _=>rfl) f.plan.prices,f.tags,f.signed,
    f.hooks,f.pointer⟩,f.keep,f.field,f.val,f.res⟩⟩,e.held⟩

theorem rawDonor (r : h.Restart sc u routes) (k : Nat) (mk : k∈h.ledger.cs) :
    bud h.ledger k∈h.front.desk.shelf.axes := by
  have e:=r.contact.phase.base.escrow.layout
  have a : h.ledger.link k∈h.ledger.ds:=List.mem_map_of_mem mk
  have one : (h.ledger.link k).1∈h.front.desk.shelf.D:=by rw [e.1];exact List.mem_map_of_mem a
  have two : (h.ledger.link k).2∈h.front.desk.shelf.E:=by rw [e.2];exact List.mem_map_of_mem a
  unfold bud
  split
  · exact List.mem_append_right _ (List.mem_append_right _ two)
  exact List.mem_append_left _ (List.mem_append_right _ one)

theorem recruitRun (r : h.Restart sc u routes) (legal : u.Legal)
    (region : Fenced t u R h.board p₀) (wide : 128≤header t)
    (old : Hooks x u.n R h.ledger routes)
    (small : ∀i∈h.front.desk.shelf.axes,i<physical u.n)
    (f : Finished sc t u d₀ R h p₀ routes storage x y) :
    ∃z,Runs sc u (reboot t) y z (rebootFee u.n) ∧
      Recruited sc t u d₀ R h p₀ routes storage x z := by
  obtain ⟨v,s,prior,m,ar,l,log,vault₀⟩:=f.numbered
  have pos:=Nat.lt_of_lt_of_le f.space.legal.1 f.space.legal.2
  have gap:=hookBound (R:=R) pos
  unfold handle depot at gap
  have old' : Hooks v u.n R h.ledger routes:=old.move (fun k mk=>small _ (rawDonor r k mk))
    (fun i l h=>vault₀ _ (by unfold handle at l;omega) (by unfold handle at h;omega))
    (fun i l h=>vault₀ _ (by unfold depot at l;omega) (by unfold depot at h;omega))
  obtain ⟨b,p,a⟩:=recoverArchiveRun r legal prior.closed region ar old' m l log wide
  obtain ⟨w,q,j⟩:=rejoinRun r a.archive a.space a.arena a.inner wide a.raw a.prices a.signed
  have g:=yards region wide pos
  obtain ⟨z,e,c,d,o⟩:=publishLockedRun j r g legal region a.inner a.archive.ctrl prior.closed.few
  refine ⟨z,(p.seq q).seq e,⟨⟨y,f,⟨c,?_,d.field.trans (j.field.trans a.field),
    d.val.trans (j.val.trans a.val),d.res.trans (j.res.trans a.res)⟩⟩,o⟩⟩
  intro i b₁ b₂ b₃ b₄ b₅ b₆
  have l:=region.place.last
  rw [d.same _ (by omega) b₄,j.keep _ b₁ b₂ b₃ b₅ b₆,a.keep _ (by omega) (by omega) (by omega)]
#print axioms Recruited.seat
#print axioms Recruited.locked
#print axioms Recruited.jumpTo
#print axioms rawDonor
#print axioms recruitRun

end PortSeat

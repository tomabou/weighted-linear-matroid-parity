import PortMaskRoom
import PortChartGaugeAxisOpen
import PortChartGaugeTrimMove
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The post-pivot raw-axis generator writes a disjoint window; the
    store is unchanged and the old and copied card descriptors remain valid. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}
open PortChart.Replay (hop jumped hopRun)

variable {E₀ : Nat}
variable {freshen : Bool} {p₀ : Nat×Nat}
variable {J' D' J₁ D₁ : Nat} {f : Nat→Gate Nat}
open PortGauge.Trim (Placement Words)
open ParityPrice (Lex)
variable {reg : PortGauge.Trim.Region} {chart : Proposal F (Lex P)}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
open PortChart (Labels)
open PortPivot (Bid)
open PortPrefix (Book)
open PortLedger (Record)
open PortWalkPath (Prepared)
open BoardCalendar (Log)
open PortBill (lines)
open PortTrace (Schedule)
variable {q : Log F P} {e : Record} {S : Labels} {v₀ : Book F P}
  {q₀ : Bid} {pool : List Nat}
open PortGauge.Trim
open PeelArray (Block)
open PortRoster.Picks (selected)

open PortChart.Exit (rack reserve graph roster)
open ParityLayout (dr dc)
open ForestLine.Executable (Shelf)

structure Axial (t : Table) (u : Input F P) (h : Harvest F P) (reg : PortGauge.Trim.Region)
    (x : Ctrl F P) (L : List Nat) : Prop where
  place : Placement t u h.board reg
  form : Seed.Form t u reg.A reg.J x h.board.newGates
  laid : Laid (physical u.n) reg h.board x
  words : Words x (control t u.n) reg
  bound : reg.A≤x.index (header t+1)
  old : x.index (control t u.n+15)=reg.old
  raw : PortGauge.Form.Raw x reg.X (rack h.board).axes
  due : charges x h.board.p reg.B (h.board.old++h.board.new)
  link : Backup.Linked (physical u.n) reg x h.board
  data : Block x.index (queueBase t u) L
  len : x.index 22=L.length
  sep : reg.E<reg.X
  backup : Backup.room (physical u.n) reg (h.board.old++h.board.new).length

theorem Account.retain (a : Account t u h reg x y L)
    (v : Geometry t u h reg x) (legal : u.Legal)
    (room : Backup.room (physical u.n) reg (h.board.old++h.board.new).length)
    (old : x.index (control t u.n+15)=reg.old)
    (due : charges x h.board.p reg.B (h.board.old++h.board.new))
    (f : Backup.Frame y z reg.X reg.V)
    (raw : PortGauge.Form.Raw z reg.X (rack h.board).axes)
    (hi : reg.V≤reg.X+physical u.n) (short : L.length≤physical u.n) :
    Axial t u h reg z L := by
  have g:=v.place.order
  have sep:=v.sep
  have upper:=v.place.lowerZone legal
  have span:=PortGauge.Deck.span t u.n
  have hd:=StencilPivotWindow.ceiling t
  have floor:=Seed.floor t u
  have m:=v.place.mask
  have dim : physical u.n=64*u.n:=rfl
  have ctr:=PortGauge.Reroll.controlEq t u.n
  have bound : reg.A≤z.index (header t+1) := by
    rw [f.ix _ (by unfold Backup.fixed;omega) (by omega)];exact a.bound
  have word : Words z (control t u.n) reg := wordsKeep a.words
    (fun i l r=>f.ix i (by unfold Backup.fixed;omega) (by omega))
  have laid : Laid (physical u.n) reg h.board z :=
    a.laid.keep v.place (fun i l _ b=>f.ix i (by unfold Backup.fixed;omega) (by omega))
  have sent : z.index reg.E=reg.J :=
    (f.ix _ (by unfold Backup.fixed;omega) (by omega)).trans a.sentinel
  refine ⟨v.place,laid.form v.place (by omega) sep word bound sent,laid,word,bound,
    (f.ix _ (by unfold Backup.fixed;omega) (by omega)).trans
      ((a.hi _ (by omega) (by omega) (by omega)).trans old),
    raw,due.move (f.value.trans a.val),a.link.move ?_,a.data.copy ?_,
    (f.ix _ (by unfold Backup.fixed;omega) (by omega)).trans a.len,sep,room⟩
  · intro i l _
    unfold Backup.base at l
    exact f.ix _ (by unfold Backup.fixed;omega) (by omega)
  intro i l r
  exact f.ix _ (by unfold Backup.fixed;omega) (by omega)

theorem axisReady (input : Prepared t u q₀ S v₀ s y r₀ q pool e)
    (p : Placement t u h.board reg) (bound : reg.A≤y.index (header t+1))
    (f : Backup.Frame y z reg.X reg.V) : Prepared t u q₀ S v₀ s z r₀ q pool e := by
  obtain ⟨hm,le⟩:=input.loaded.space.legal
  have o:=p.order
  have b:=Seed.space t u hm le
  have span:=PortGauge.Deck.span t u.n
  have hd:=StencilPivotWindow.ceiling t
  have bot:=Seed.bottom t u.n
  have ctr:=PortGauge.Reroll.controlEq t u.n
  have copy : PortCopyFrame.Frame t u y z := by
    refine ⟨Nat.le_of_eq (f.ix _ (by unfold Backup.fixed;omega) (by omega)).symm,?_,f.result⟩
    intro i l r _
    exact f.ix _ (by unfold Backup.fixed;omega) (by omega)
  refine copy.move input (StencilPivotWindow.keep input.resident.buffer ?_ (fun i _=>congrFun f.field i))
  intro i e
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ y.index (header t+1)≤i at e
  exact f.ix _ (by unfold Backup.fixed;omega) (by omega)

#print axioms Account.retain
#print axioms axisReady
end Masks
end PortTwin

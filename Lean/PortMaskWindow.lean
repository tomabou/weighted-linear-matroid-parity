import PortMaskTrim
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Exact disjointness and an adapter for writing the raw key/bud
backup between the post-pivot axis tape and the cut mask bank. -/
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
theorem orderSize {u : Input F P} (h : 0<u.m) (le : u.m≤u.n) (t : Table) :
    49≤scratch t u ∧ scratch t u+physical u.n≤extent t u ∧
    extent t u+physical u.n≤control t u.n := by
  obtain ⟨_,p,q⟩:=Seed.space t u h le
  have e:=PortRoster.bounds t u
  unfold scratch;have d : physical u.n=64*u.n:=rfl;omega


theorem wordsKeep (a : Words x Z reg) (pass : ∀i,Z≤i → i≤Z+12 → y.index i=x.index i) :
    Words y Z reg := by
  constructor <;> rw [pass _ (by omega) (by omega)]
  exact a.start
  exact a.stop
  exact a.old
  exact a.mask
  exact a.rows
  exact a.cols
  exact a.boundary
  exact a.labels
  exact a.colLabels
  exact a.endLabels
  exact a.signed
  exact a.cache
  exact a.queue

variable [Field F] [DecidableEq F]

theorem Laid.keep (v : Laid (physical u.n) reg chart x) (p : Placement t u chart reg)
    (pass : ∀i,reg.B≤i → i<reg.A → i<reg.E ∨ reg.R≤i → y.index i=x.index i) :
    Laid (physical u.n) reg chart y := by
  have a:=p.order
  have h:=p.fit
  rw [List.length_append,Nat.mul_add] at h
  have eq:=gatesLength chart
  have j:=p.middle
  have e:=p.last
  refine ⟨v.prior.keep ?_ ?_,v.next.keep ?_ ?_⟩
  · rw [eq.1];exact fun i l r=>pass i l (by omega) (by omega)
  · rw [eq.1];exact fun i l r=>pass i (by omega) (by omega) (by omega)
  · rw [eq.2.1];exact fun i l r=>pass i (by omega) (by omega) (by omega)
  rw [eq.2.1];exact fun i l r=>pass i (by omega) (by omega) (by omega)

variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

structure Geometry (t : Table) (u : Input F P) (h : Harvest F P)
    (reg : PortGauge.Trim.Region) (x : Ctrl F P) : Prop where
  place : Placement t u h.board reg
  sep : reg.E<reg.X
  bound : reg.A≤x.index (header t+1)
  ctrl : Words x (control t u.n) reg
  links : Raw (physical u.n) reg.T h.front.desk.vacant h.ledger x
  masks : drafts (physical u.n) h.front.desk.vacant h.ledger x reg.B reg.R (h.board.old++h.board.new)

theorem Geometry.keep (v : Geometry t u h reg x)
    (pass : ∀i,header t+1≤i → i<reg.A → i<reg.E ∨ reg.R≤i → y.index i=x.index i) :
    Geometry t u h reg y := by
  have a:=v.place.order
  have l:=PortGauge.Reroll.controlEq t u.n
  have endAt:=v.place.endAt
  have hi:=v.place.fit
  have sep:=v.sep
  refine ⟨v.place,sep,?_,wordsKeep v.ctrl (fun i u e=>pass i (by omega) (by omega) (by omega)),
    v.links.keep (fun i u e=>pass i (by omega) (by omega) (by omega)),
    v.masks.keep (fun i u e=>pass i (by omega) (by omega) (by omega))
      (fun i u e=>pass i (by omega) (by omega) (by omega))⟩
  rw [pass _ (by omega) (by omega) (by omega)]
  exact v.bound

#print axioms Laid.keep
#print axioms Geometry.keep
end Masks
end PortTwin

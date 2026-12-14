import PortMaskStrips
import PortChartGaugeTrimRegion
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Translate generated cards into the actual cleanup and physical
installation formats, including the post-pivot trim's exact address stride. -/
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

theorem full.polish (v : full N M x J D ps) (lo : M+N≤J) (endAt : J+7*ps.length≤D)
    (room : D+N*ps.length≤A) : PortGauge.Polish.list N M A x J ps := by
  induction ps generalizing J D with
  | nil=> trivial
  | cons p ps ih=>
    rw [List.length_cons] at endAt room
    rw [Nat.mul_succ] at room
    have c:=v.1
    refine ⟨⟨lo,by omega,c.tip,c.bud,c.mode,?_,?_,?_,c.work,c.row,c.col⟩,
      ih v.2 (by omega) (by omega) (by omega)⟩
    · rw [c.ptr];omega
    · rw [c.ptr];omega
    rw [c.ptr];exact c.source

theorem full.address (v : full N M x J D ps) (len : ps.length=keys.length) :
    PortGauge.Trim.ptrs x N J D keys := by
  induction ps generalizing keys J D with
  | nil=> cases keys with
    | nil=> trivial
    | cons _ _=>simp at len
  | cons p ps ih=>
    cases keys with
    | nil=>simp at len
    | cons _ _=> exact ⟨v.1.ptr,ih v.2 (by simpa using len)⟩

structure Laid (N : Nat) (reg : PortGauge.Trim.Region) (chart : Proposal F (Lex P))
    (x : Ctrl F P) : Prop where
  prior : full N reg.M x reg.B reg.R chart.oldGates
  next : full N reg.M x reg.J (reg.R+N*chart.old.length) chart.newGates

theorem gatesLength (b : Proposal F (Lex P)) :
    b.oldGates.length=b.old.length ∧ b.newGates.length=b.new.length ∧
    b.gates.length=(b.old++b.new).length := by
  simp [Proposal.gates,Proposal.oldGates,Proposal.newGates,ParityConnect.reserved]

theorem Laid.all (v : Laid N reg chart x) (ptr : reg.J=reg.B+7*chart.old.length) :
    full N reg.M x reg.B reg.R chart.gates := by
  apply v.prior.append
  rw [(gatesLength chart).1,←ptr]
  exact v.next

theorem Laid.address (v : Laid N reg chart x) (ptr : reg.J=reg.B+7*chart.old.length) :
    PortGauge.Trim.ptrs x N reg.B reg.R (chart.old++chart.new) :=
  (v.all ptr).address (gatesLength chart).2.2

variable [Field F] [DecidableEq F]

theorem Laid.polish (v : Laid (physical u.n) reg chart x) (p : Placement t u chart reg)
    (low : reg.M+physical u.n≤reg.B) :
    PortGauge.Polish.list (physical u.n) reg.M reg.A x reg.B chart.gates := by
  have g := gatesLength chart
  have o := p.order
  apply (v.all p.middle).polish low
  · rw [g.2.2,←p.endAt];omega
  rw [g.2.2];exact p.fit

theorem Laid.form (v : Laid (physical u.n) reg chart x) (p : Placement t u chart reg)
    (low : reg.M+physical u.n≤reg.B) (sep : reg.E<reg.X)
    (words : Words x (control t u.n) reg) (bound : reg.A≤x.index (header t+1))
    (last : x.index reg.E=reg.J) :
    Seed.Form t u reg.A reg.J x chart.newGates := by
  have o:=p.order
  have e : reg.J+7*chart.newGates.length=reg.E := by rw [(gatesLength chart).2.1,←p.last]
  have m : reg.M=scratch t u:=p.mask
  have z := Seed.Control.item words
  rw [m,p.queue] at z
  refine ⟨bound,by omega,by omega,by rw [e];exact z,?_,by rw [e];exact last⟩
  rw [e,←m]
  apply v.next.bare (by omega) (by omega) (by omega)
  have h:=p.fit
  rw [List.length_append,Nat.mul_add] at h
  rw [(gatesLength chart).2.1];omega

#print axioms Laid.address
#print axioms Laid.polish
#print axioms Laid.form
end Masks
end PortTwin

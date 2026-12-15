import PortSeedBuild
import PortCopyFrame
import PortPeelLead
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The real queue occupies two banks: compact raw-label pointers
in the first half, an oriented working mask in the second. Both
are separated from paid persistent metadata. -/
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

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}

open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortChart.Exit (Harvest)
open StencilClipSpec (agrees)
open PeelArray (Block)
open RollCode (Tape)
variable {R C L : List Nat} {h : Harvest F P} {Y : Tape F}

def scratch (t : Table) (u : Input F P) := queueBase t u+physical u.n

theorem scratchStop (t : Table) (u : Input F P) :
    scratch t u+physical u.n=positions t u := by
  unfold scratch positions physical;omega

theorem bottom (t : Table) (n : Nat) : key t n+2=archive t n := by
  rw [PortGauge.Deck.span]
  unfold archive physical;omega

theorem floor (t : Table) (u : Input F P) : key t u.n+2≤queueBase t u := by
  rw [bottom]
  unfold queueBase PortChart.flags;omega

theorem space (t : Table) (u : Input F P) (hm : 0<u.m) (le : u.m≤u.n) :
    positions t u≤extent t u+physical u.n ∧
    extent t u+physical u.n≤top t u ∧ top t u≤control t u.n := by
  rw [PortGauge.Reroll.controlEq]
  unfold top PortFreshBank.base PortFreshBank.cap PortFreshPairs.quota PortBill.lines
    extent positions queueBase PortChart.flags archive physical ParityPriceDigits.count Input.n
  unfold Input.n at le
  omega

structure Form (t : Table) (u : Input F P) (A J : Nat) (x : Ctrl F P)
    (ps : List (Gate Nat)) : Prop where
  bound : A≤x.index (header t+1)
  start : control t u.n+14≤J
  stop : J+7*ps.length<A
  control : Control x (PortGauge.Reroll.control t u.n) J (J+7*ps.length) (scratch t u) (queueBase t u)
  raw : blanks (physical u.n) (scratch t u) A (J+7*ps.length) x J ps
  sentinel : x.index (J+7*ps.length)=J

theorem Form.plan (v : Form t u A J x ps) (hm : 0<u.m) (le : u.m≤u.n) :
    Plan t u (queueBase t u) (scratch t u) A J x ps := by
  obtain ⟨a,b,c⟩ := space t u hm le
  have f := floor t u
  have bot : queueBase t u≤scratch t u := Nat.le_add_right _ _
  have eq := scratchStop t u
  have hi := v.start
  have last := v.stop
  exact ⟨⟨by omega,by omega,v.bound⟩,f,Nat.le_refl _,by omega,hi,last,v.control,v.raw,v.sentinel⟩

theorem Done.frame (v : Done t u (queueBase t u) (scratch t u) J x y ps xs)
    (hm : 0<u.m) (le : u.m≤u.n) (start : control t u.n+14≤J) :
    PortCopyFrame.Frame t u x y := by
  obtain ⟨a,b,c⟩ := space t u hm le
  have f := floor t u
  have qs : queueBase t u≤scratch t u := Nat.le_add_right _ _
  have floor := PortGauge.Deck.floor t u.n
  have hi := StencilPivotWindow.ceiling t
  have eq := scratchStop t u
  have bot := bottom t u.n
  have low := PortGauge.Deck.span t u.n
  refine ⟨Nat.le_of_eq (v.keep _ (by omega) (by omega) (by omega) (by omega) (by omega)).symm,?_,v.res⟩
  exact fun k l r e=>v.keep k (by omega) (by omega) (by omega) (by omega) (by omega)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem Done.window (v : Done t u (queueBase t u) (scratch t u) J x y ps xs)
    (hm : 0<u.m) (le : u.m≤u.n) (p : Form t u A J x ps) :
    PortCopyRoster.Window t u (scratch t u) A J y ps := by
  obtain ⟨_,b,c⟩ := space t u hm le
  have g := p.start
  exact ⟨Nat.le_add_right _ _,Nat.le_of_eq (scratchStop t u),by omega,p.stop,v.rewind⟩

theorem blanks.pass (q : blanks N M A E x J ps) (keep : ∀k,J≤k → k<A → y.index k=x.index k) :
    blanks N M A E y J ps := by
  induction ps generalizing J with
  | nil => trivial
  | cons p ps ih =>
    have h := q.1
    have l := h.room
    have u := h.high
    have a := h.first
    have b := h.last
    refine ⟨⟨h.low,l,u,(keep _ (by omega) (by omega)).trans h.tip,
      (keep _ (by omega) (by omega)).trans h.bud,(keep _ (by omega) (by omega)).trans h.mode,
      ?_,?_,?_,h.toRow,h.toCol⟩,ih q.2 (fun k e=>keep k (by omega))⟩
    · rw [keep _ (by omega) (by omega)];exact a
    · rw [keep _ (by omega) (by omega)];exact b
    intro i r
    rw [keep (J+3) (by omega) (by omega),keep _ (by omega) (by omega),h.source i r]

theorem Form.peeled (p : Form t u A J x ps) (hm : 0<u.m) (le : u.m≤u.n)
    (g : PortPeelABI.Guard t (physical u.n) (directory t u.n) (queueBase t u) (tape x) Y) (pc : Nat) :
    Form t u A J (pack x Y pc) ps := by
  obtain ⟨a,b,c⟩ := space t u hm le
  have start := p.start
  have stop := p.stop
  have hi := p.bound
  have upper : queueBase t u+2*physical u.n=positions t u := rfl
  have bot : StencilPivotCursor.key (directory t u.n) (physical u.n)+2≤queueBase t u := floor t u
  have keep (i : Nat) (l : PortGauge.Reroll.control t u.n≤i) (r : i<A) : (pack x Y pc).index i=x.index i :=
    g.fixed i (by omega) (Nat.lt_of_lt_of_le r hi) (.inr (by omega))
  refine ⟨Nat.le_trans p.bound g.base,start,stop,p.control.keep (fun k l r=>keep k l (by omega)),
    ?_,(keep _ (by omega) (by omega)).trans p.sentinel⟩
  have frame (k : Nat) (l : J≤k) (r : k<A) := keep k (by omega) r
  exact blanks.pass p.raw frame

#print axioms space
#print axioms Form.peeled
#print axioms Done.frame
end Seed
end PortTwin

import WordGiftRig
import WordFieldOne
namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (FrameIn)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

structure Still (src dst : Frontline F P) : Prop where
  axes : dst.desk.shelf.axes=src.desk.shelf.axes
  rows : dst.desk.shelf.rows=src.desk.shelf.rows
  bl : dst.desk.s.g.block=src.desk.s.g.block

theorem Still.agree (h : Still src dst) (v : Indexed src name top) :
    Agree src dst name name top top:=by
  have a : live dst=live src:=by unfold live;rw [h.axes]
  exact ⟨⟨by rw [a];exact v.lt,by rw [a];exact v.inj⟩,Nat.le_refl _,fun _ _ _=>rfl,
    fun _ u y=>False.elim (u (a ▸ y))⟩

theorem Still.direct (h : Still src dst) (v : Directory b n D N X src name) :
    Directory b n D N X dst name:=by
  refine ⟨v.lo,v.hi,v.cap,?_,?_,?_,?_⟩
  · intro i mi
    rw [h.axes] at mi
    have a:=v.hdr i mi
    exact ⟨a.base,a.endAt,a.cap,by rw [h.bl];exact a.block,by rw [h.rows];exact a.row,a.label,a.limit⟩
  · intro i hi absent;unfold Pane.live at absent;rw [h.axes] at absent;exact v.absent i hi absent
  · rw [h.axes];exact v.ptr
  rw [h.axes];exact v.list

def proj (rev : Bool) (i j t : Nat) := spec (.project rev i j t)

structure Motion (src dst : Frontline F P) (rev : Bool) (i j t : Nat) : Prop extends Still src dst where
  action : Change src dst (.project rev i j t) []
  ok : Safe src dst (proj rev i j t)
  item : live src t

theorem Motion.fits (h : Motion src dst rev i j t) (m : Indexed src name top) (bound : top≤N) :
    WordField.Painter.Fits dst name N (proj rev i j t) (.project rev) N (name t):=by
  have right (l : Nat) (hi : live dst l) : name l=name t ↔ l=t:=by
    have a:=h.toStill.agree m
    have g : live dst t:=by unfold live;rw [h.axes];exact h.item
    exact ⟨a.inj l t hi g,fun q=>congrArg name q⟩
  refine ⟨⟨by cases rev <;>rfl,?_⟩,by cases rev <;>rfl,by cases rev <;>rfl⟩
  intro l hl
  have lo:=Nat.lt_of_lt_of_le ((h.toStill.agree m).lt l hl) bound
  cases rev <;> simp [Job.mode,WordField.Painter.choose,Nat.not_lt_of_ge (Nat.le_of_lt lo),
    lo,proj,spec,right l hl] <;> split <;> simp_all

theorem Motion.outcome (h : Motion src dst rev i j t) (m : Model src name top S)
    (sparse : src.desk.shelf.Sparse) (bd : FiveStore.width S<w) :
    let op:=(proj rev i j t).op src dst name
    ∃U l,tick w S op=some (U,l) ∧ Counted w S U [op] 1 0 ∧
      Model dst name top U ∧ l*w+FiveStore.width U≤FiveStore.width S+1 ∧ l≤1:=by
  intro op
  obtain ⟨U,cost,out⟩:=WordField.Gate.execute m sparse (h.toStill.agree m.toIndexed) h.action w
  have cost' : Counted w S U [op] 1 0:=cost
  obtain ⟨_,l,g,fee⟩:=cost'.width bd
  have limit : l≤1:=by
    by_contra! v
    have:=Nat.mul_le_mul_right w (show 2≤l by omega);omega
  rw [FiveStoreBudget.run] at g
  cases e : tick w S op with
  | none=>rw [e] at g;contradiction
  | some r=>
    obtain ⟨V,k⟩:=r
    rw [e] at g
    simp only [Option.bind_some,FiveStoreBudget.run,Option.map_some,Nat.add_zero,Option.some.injEq,
      Prod.mk.injEq] at g
    obtain ⟨rfl,rfl⟩:=g
    exact ⟨_,_,rfl,cost',out,fee,limit⟩

def direct (s : Frontline F P) (i j : Nat) (swing : Bool) : Frontline F P :=
  if swing then ⟨s.desk.swing i j,s.mark,s.pool⟩ else ⟨s.desk.scrub i j,s.mark,s.pool⟩

def arc (s : Frontline F P) (i j : Nat) :=
  s.desk.route s.mark (s.desk.indexedFork i j)

def response (swing : Bool) (l r : Nat) :=
  if swing then Desk.Response.swing l r else Desk.Response.scrub l r

theorem motion (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (act : arc s.line i j=response rev l c) :
    let a:=s.line.desk.s
    let d:=if rev then l else a.entry l
    let t:=if rev then a.entry l else l
    a.g.role l=.plus ∧ a.prev (a.g.block l)=some c ∧
    Motion s.line (direct s.line l c rev) (a.g.pos d) d c t:=by
  have st:=r.en.reached.authorized.1.state.mounted.st
  have g:=st.armed.ready.live
  have f:=g.routed st.armed.ready.active meet (g.forkRead meet same)
  unfold arc at act;rw [act] at f
  cases rev
  · cases f with
    | scrub d _ =>
      refine ⟨d.plus,d.parent,⟨rfl,rfl,rfl⟩,WordField.scrub _ _ _,?_,g.live d.plus⟩
      exact ((WordField.Gate.projection g st.armed.ready.side (i:=l)
        (z:=direct s.line l c false) (g.links _ _ d.plus d.parent)).resolve_left (by intro h;contradiction)).1
  cases f with
  | swing u d _ =>
    refine ⟨u.sends,u.parent,⟨rfl,rfl,rfl⟩,WordField.swing _ _ _,?_,g.bound _ u.marked.1⟩
    exact ((WordField.Gate.projection g st.armed.ready.side (i:=s.line.desk.s.entry l)
      (z:=direct s.line l c true) d).resolve_left (by intro h;contradiction)).1

#print axioms motion
#print axioms Motion.outcome
end Flow
end WordRAM.Native.Consult.Track

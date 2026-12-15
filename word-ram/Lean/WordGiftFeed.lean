import WordGiftExtract
import WordGiftCampus
import WordGiftLanes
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

structure Feed where
  row : Expr
  col : Expr
  item : Expr
  direction : Expr

structure Values (H : File b) (r c l : Nat) (rev : Bool) (e : Feed) : Prop where
  row : Ask H e.row r
  col : Ask H e.col c
  item : Ask H e.item l
  direction : Ask H e.direction (if rev then 0 else 1)

theorem takeReg (h : Hold H G) (a : atReg H.env B₀ n) (ntr : B₀≠.terms) :
    atReg G.env B₀ n:=by unfold atReg;rw [h.same _ ntr];exact a

theorem askReg (a : atReg H.env B₀ n) (ntr : B₀≠.terms) :
    Ask H (.reg B₀) n:=fun _ g=>Reads.reg (takeReg g a ntr)

theorem fetchKey (c : Const H.env) (a : Ask H E n) (hi : i≤33)
    (m : get H.main .gram 8 i n=t) : Ask H (fetch8 i E) t:=by
  intro G e
  have q:=fetch8Read (Y:=G.main) (e.keep c) (a G e) hi
  rw [e.main,m] at q;rw [e.main];exact q

theorem askSwap (v : Bool) (a : Ask H E (if v then 0 else 1))
    (l : Ask H E₁ i) (r : Ask H E₂ j) : Ask H (.test E E₁ E₂) (if v then i else j):=by
  intro G e
  cases v
  · exact (a G e).no (by decide) (r G e)
  exact (a G e).yes (l G e)

/-- Evaluate the recorded gate, not a mark: on a reversed direct arc the mark
is the active bud and the gate is the other exposed entrance. -/
theorem gateAt (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (w : Entry.Wired H.main s.line.desk.s) (c : Const H.env)
    (a : atReg H.env B₀ (s.line.desk.s.g.block i)) (ntr : B₀≠.terms)
    (send : s.line.desk.s.g.role i=.plus) :
    Ask H (fetch8 19 (moreE B₀)) (s.line.desk.s.entry i):=by
  exact fetchKey c (fun _ e=>shifted (e.keep c) (takeReg e a ntr) (r.live.room i send))
    (by decide) (w i send)

def projectFeed (d r e : Expr) : Feed :=
  let φ:=fetch8 14 d
  let p:=fetch8 13 d
  ⟨.test φ p r,.test φ r p,fetch8 13 e,φ⟩

theorem projectValues (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (data : ∀i∈s.line.desk.shelf.axes, Decode.Data H.main s.line name i)
    (c : Const H.env) (hd : Ask H E₀ i) (hr : Ask H E₁ (name j)) (he : Ask H E₂ t)
    (a : live s.line i) (g : live s.line t) :
    let rev:=s.line.desk.s.g.pos i
    let J:=spec (.project rev i j t)
    Values H (name J.row) (name J.col) (name t) rev (projectFeed E₀ E₁ E₂):=by
  have row:=fetchKey c hd (by decide) (data i a).row
  have pitch:=fetchKey c hd (by decide) (data i a).fwd
  have last:=fetchKey c he (by decide) (data t g).fwd
  have o:=r.en.reached.authorized.1.state.mounted.st.armed.ready.side
  have sign : Decode.side s.line i=(if s.line.desk.s.g.pos i then 0 else 1):=by
    unfold Decode.side
    split
    next m=>rw [o.1 i m];rfl
    next m=>rw [o.2 i ((List.mem_append.mp a).resolve_left m)];rfl
  rw [sign] at row
  have l:=askSwap _ row pitch hr
  have u:=askSwap _ row hr pitch
  dsimp only
  cases h : s.line.desk.s.g.pos i <;> rw [h] at row l u <;> exact ⟨l,u,last,row⟩

def packet (key self sibling : Reg) (swing : Bool) :=
  let e:=fetch8 19 (moreE key)
  if swing then projectFeed (.reg self) (.reg sibling) e
  else projectFeed e (.reg sibling) (.reg self)

theorem directValues (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (data : ∀i∈s.line.desk.shelf.axes, Decode.Data H.main s.line name i)
    (w : Entry.Wired H.main s.line.desk.s) (c : Const H.env)
    (child : atReg H.env B₀ (s.line.desk.s.g.block i)) (self : atReg H.env B₁ i)
    (other : atReg H.env B₂ (name j)) (clear : B₀≠.terms ∧ B₁≠.terms ∧ B₂≠.terms)
    (send : s.line.desk.s.g.role i=.plus)
    (prev : s.line.desk.s.prev (s.line.desk.s.g.block i)=some j)
    (swing : Bool) :
    let d:=if swing then i else s.line.desk.s.entry i
    let t:=if swing then s.line.desk.s.entry i else i
    let rev:=s.line.desk.s.g.pos d
    let J:=spec (.project rev d j t)
    Values H (name J.row) (name J.col) (name t) rev (packet B₀ B₁ B₂ swing):=by
  have g:=r.en.reached.authorized.1.state.mounted.st.armed.ready.live
  have d:=g.live send
  have t:=g.bound _ (g.book.entrance send prev).1
  have e:=gateAt r w c child clear.1 send
  have a:=askReg self clear.2.1
  have b:=askReg other clear.2.2
  cases swing
  · exact projectValues r data c e b a t d
  exact projectValues r data c a b e d t

#print axioms directValues
end Flow
end WordRAM.Native.Consult.Track

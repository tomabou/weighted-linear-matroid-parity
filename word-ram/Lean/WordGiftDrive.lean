import WordGiftCircuit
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

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

def scanBill (N C : Nat) := 548+309*N+409*C+45

structure Prepared (T : TensorBlocks.Table) (inp : Input F P) (sc : Scalars P) (s : Sheet F P)
    (name : Nat→Nat) (S : FiveStore.Store F) (X : Tape F) (H G : File b)
    (n top : Nat) (Q : Slots) (V : Store) (M : Nat→Int) (D₀ : Nat→Nat) (m K i j : Nat) : Prop where
  live : FrameIn T inp sc s name S X G n top Q V M D₀ m K
  act : Names G s X name n i j
  mark : Marker.Stored G.main s.line
  data : ∀i∈s.line.desk.shelf.axes,Decode.Data G.main s.line name i
  wire : Entry.Wired G.main s.line.desk.s
  aux : G.aux=H.aux
  pages : Sweep.Preserved H G

variable {ex' : Exits}

theorem routeRun (r : FrameIn a.tab inp sc s name S X H n top Q V M D₀ m K)
    (d : Display C x X σ n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (pin : Roots H s name X n s.line.desk.meet)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (w : Entry.Wired H.main s.line.desk.s)
    (site : Sweep.Bound a.tab b q prog)
    (loc : Lines b (q+43) (block a front ex exit (q+43) alt) prog)
    (pos : σ.pc.val=q) (room : Small b 66) (head : Small b (header a.tab+5)) :
    ∃τ G v t,Run C I prog ⟨σ,H⟩ (.step (atPC τ G v)) t ∧
      t≤scanBill (physical inp.n) s.book.cs.length ∧
      Prepared a.tab inp sc s name S X H G n top Q V M D₀ m K i j ∧ Display C x X τ n ∧
      ((v=alt ∧ arc s.line i j=.fuse) ∨ Directed s i j name G a front ex exit v prog):=by
  obtain ⟨τ,G,u,go,fee,live,d',names,mark,data,aux,pages⟩:=Sweep.held (I:=I) r d buf pin meet same
    site pos room head
  have g:=Sweep.connected pages w room
  obtain ⟨v,t,run,bill,out⟩:=routed (C:=C) (I:=I) (σ:=τ) live meet same data g names loc
  exact ⟨τ,G,v,_,go.append run,by unfold scanBill;omega,
    ⟨live,names,mark,data,g,aux,pages⟩,d',out⟩

theorem drive (r : FrameIn a.tab inp sc s name S X H n top Q V M D₀ m K)
    (d : Display C x X σ n) (wts : Ix b→Word b)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (pin : Roots H s name X n s.line.desk.meet)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (w : Entry.Wired H.main s.line.desk.s)
    (high : directory a.tab inp.n+64*physical inp.n+2≤X.ix (header a.tab+1))
    (pos : σ.pc.val=Bridge.startAt a.tab front rest)
    (word : Small b 66) (head : Small b (header a.tab+5))
    (eq : prog=image a front rest ex exit alt more back)
    (cap : Small b ((deck a front rest ex exit alt more).length+140)) (stop : Small b exit)
    (inside : Inside a (deck a front rest ex exit alt more) {ex with appeal:=front.length} exit n)
    (pre : Start prog inp (pack x X pc) n)
    (room : ∀e∈menu,Small b (n+bound a e inp.n 1)) :
    ∃τ G v t,Run C (env C inp wts) prog ⟨σ,H⟩ (.step (atPC τ G v)) t ∧
      t≤scanBill (physical inp.n) s.book.cs.length ∧
      Prepared a.tab inp sc s name S X H G n top Q V M D₀ m K i j ∧ Display C x X τ n ∧
      ((v=alt ∧ arc s.line i j=.fuse) ∨
      (∃Z J U l cost,
        Run C (env C inp wts) prog (atPC τ G v) (.step (state C J (pack x Z (ex.edit .rank)))) cost ∧
        (∃e∈menu,cost≤bound a e inp.n l) ∧
        Rank a {ex with appeal:=front.length} prog inp (s.line.joining i j) name x X Z S U G J top (n+cost) l)):=by
  have h:=(Bridge.installed a ex exit front rest (extend a front rest ex exit alt more) back cap stop).2
  have loc:=positioned (back:=back) cap
  change Sweep.Bound _ _ _ (image a front rest ex exit alt more back) at h
  rw [←eq] at h loc
  obtain ⟨τ,G,v,t,go,fee,pr,dp,out⟩:=routeRun (I:=env C inp wts) r d buf pin meet same w h loc pos word head
  refine ⟨τ,G,v,t,go,fee,pr,dp,?_⟩
  rcases out with f|job
  · exact .inl f
  exact .inr (projection pr.live dp pr.act.const wts buf high head
    (back:=back) eq inside pre job room)

#print axioms drive
end Flow
end WordRAM.Native.Consult.Track

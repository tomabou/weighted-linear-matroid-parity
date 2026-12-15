import WordGiftNavigate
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


variable {alt : Nat}

def menu := [left true,left false,right true,right false]

def Directed (s : Sheet F P) (i j : Nat) (name : Nat→Nat) (H : File b)
    (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (ex : Exits) (exit p : Nat) (prog : List Code) :=
  ∃e∈menu,∃d c t rev,
    Motion s.line (s.line.joining i j) rev d c t ∧
    Values H (name (proj rev d c t).row) (name (proj rev d c t).col) (name t) rev e ∧
    Lines b p (lane a front ex exit p e) prog

theorem directAt (r : FrameIn a.tab inp sc s name S X H n top Q V M D₀ m K)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (data : ∀i∈s.line.desk.shelf.axes, Decode.Data H.main s.line name i)
    (w : Entry.Wired H.main s.line.desk.s) (c₀ : Const H.env)
    (child : atReg H.env B₀ (s.line.desk.s.g.block l)) (self : atReg H.env B₁ l)
    (other : atReg H.env B₂ (name c)) (clear : B₀≠.terms ∧ B₁≠.terms ∧ B₂≠.terms)
    (act : arc s.line i j=response rev l c)
    (sel : packet B₀ B₁ B₂ rev∈menu)
    (loc : Lines b p (lane a front ex exit p (packet B₀ B₁ B₂ rev)) prog) :
    Directed s i j name H a front ex exit p prog:=by
  obtain ⟨send,prev,h⟩:=motion r meet same act
  have v:=directValues r data w c₀ child self other clear send prev rev
  rw [←acting act] at h
  exact ⟨_,sel,_,_,_,_,h,v,loc⟩

theorem routed (r : FrameIn a.tab inp sc s name S X H n top Q V M D₀ m K)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (data : ∀i∈s.line.desk.shelf.axes, Decode.Data H.main s.line name i)
    (w : Entry.Wired H.main s.line.desk.s) (pins : Names H s X name n i j)
    (loc : Lines b p (block a front ex exit p alt) prog) :
    ∃u t,Run C I prog (atPC σ H p) (.step (atPC σ H u)) t ∧ t≤45 ∧
      ((u=alt ∧ arc s.line i j=.fuse) ∨ Directed s i j name H a front ex exit u prog):=by
  have act:=code r.en.reached.authorized.1.state.mounted.st.armed.ready.live meet same
  dsimp only at act
  have size : decideAt s.line i j≤4:=by
    rcases act with a|a|a|a|a <;> rw [a.1] <;> decide
  obtain ⟨u,t,go,bill,site⟩:=choose (I:=I) (C:=C) (σ:=σ) loc pins.route size pins.const
  obtain ⟨key₁,key₂,_,a₁,a₂⟩:=pins.roots i j meet
  refine ⟨u,t,go,bill,?_⟩
  rcases act with h|h|h|h|h <;> rw [h.1] at site
  · exact .inl ⟨site,h.2⟩
  · exact .inr (directAt (rev:=true) r meet same data w pins.const key₁ pins.left a₂ (by decide)
      h.2 (.head _) site)
  · exact .inr (directAt (rev:=false) r meet same data w pins.const key₁ pins.left a₂ (by decide)
      h.2 (.tail _ (.head _)) site)
  · exact .inr (directAt (rev:=true) r meet same data w pins.const key₂ pins.right a₁ (by decide)
      h.2 (.tail _ (.tail _ (.head _))) site)
  exact .inr (directAt (rev:=false) r meet same data w pins.const key₂ pins.right a₁ (by decide)
      h.2 (.tail _ (.tail _ (.tail _ (.head _)))) site)


structure Rank (a : Recipe .rect (2*k) (4*k+1)) (ex : Exits) (prog : List Code)
    (inp : Input F P) (dst : Frontline F P) (name : Nat→Nat) (x : Ctrl F P)
    (X Z : Tape F) (S U : FiveStore.Store F) (H G : File b) (top n t : Nat) : Prop where
  fee : t*(width inp.n)+FiveStore.width U≤FiveStore.width S+1
  hold : Hold H G
  start : Start prog inp (pack x Z (ex.edit .rank)) n
  buf : Buffer a.tab U (physical inp.n) (width inp.n) (directory a.tab inp.n) Z
  model : Model dst name top U
  dir : Directory b n (directory a.tab inp.n) (physical inp.n) Z dst name
  archive : kept (directory a.tab inp.n) (physical inp.n) inp Z
  high : X.ix (header a.tab+1)≤Z.ix (header a.tab+1)
  same : ∀u,directory a.tab inp.n+11*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u

theorem projection (r₀ : FrameIn a.tab inp sc s name S X H n top Q V M D₀ m K)
    (d : Display C x X σ n) (fixed : Const H.env)
    (wts : Ix b→Word b) (buf : Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (high : directory a.tab inp.n+64*physical inp.n+2≤X.ix (header a.tab+1))
    (head : Small b (header a.tab+5))
    (eq : prog=fullProgram a front ex exit back) (inside : Inside a front ex exit n)
    (pre : Start prog inp (pack x X pc) n)
    (job : Directed s i j name H a front ex exit p prog)
    (room : ∀e∈menu,Small b (n+bound a e inp.n 1)) :
    ∃Z G U t cost,
      Run C (env C inp wts) prog (atPC σ H p) (.step (state C G (pack x Z (ex.edit .rank)))) cost ∧
      (∃e∈menu,cost≤bound a e inp.n t) ∧
      Rank a ex prog inp (s.line.joining i j) name x X Z S U H G top (n+cost) t:=by
  obtain ⟨e,me,_,_,_,_,act,vals,loc⟩:=job
  have cap:=loc.cap
  have ok : Small b p:=cap.down (Nat.le_add_right ..)
  have disp : Display C x X (Ordinary.go σ p) n:=⟨d.fixed,d.data,d.out,d.low⟩
  obtain ⟨Z,G,U,t,cost,run,fee,net,held,st,bf,model,dr,hi,save⟩:=execute r₀ disp fixed wts buf
    (by omega) head loc (idx_eq ok) eq inside pre act vals (room e me)
  exact ⟨_,_,_,_,_,run,⟨_,me,fee⟩,net,held,st,bf,model,dr,
    ⟨(save _ (by unfold Seal.slot;omega) (by unfold Seal.slot;omega)).trans r₀.archive.1,
    (save _ (by unfold Seal.slot;omega) (by unfold Seal.slot;omega)).trans r₀.archive.2⟩,hi,save⟩

#print axioms routed
#print axioms projection
end Flow
end WordRAM.Native.Consult.Track

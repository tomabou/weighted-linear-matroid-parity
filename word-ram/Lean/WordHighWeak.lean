import WordGiftInput
namespace WordRAM.Native.Consult.Cross
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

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


/-- Price registers held during the incremental phase. The D₀ argument is a legacy
coordinate-map convention, not an assertion that inactive prices are materialized.
Those are explicitly settled by the exit program. -/
structure Light (H:File b) (sc:Scalars P) (inp:Input F P) (s:Sheet F P)
    (V:Store) (M:Nat→Int) (m R w K:Nat) (Q:Slots) (D₀:Nat→Nat):Prop where
  store : TripleTable H V M m R w K
  keys : FieldCPU.Gift.Restore.Registers sc inp s V M Q m w
  saved : get H.main .gram 13 0 1=(Q.origin:Nat)
  ordered : Low32.Salary.Roster.Journal.Placed H.main s
  mask : Chrono.Index H.main (physical inp.n) s.book

theorem Light.banks (s0:Light H sc inp s V M m R w K Q D₀)
    (tab:TripleTable G V M m R w K) (eq:G.main .gram=H.main .gram):
    Light G sc inp s V M m R w K Q D₀:=by
  have getEq (i j k:Nat):get G.main .gram i j k=get H.main .gram i j k:=by
    unfold get;rw [eq]
  have r:=s0.ordered
  have k:=s0.mask
  exact ⟨tab,s0.keys,(getEq ..).trans s0.saved,
    ⟨fun _ mi=>(getEq ..).trans (r.left _ mi),fun _ mi=>(getEq ..).trans (r.right _ mi),
      fun _ mi=>(getEq ..).trans (r.keys _ mi),(getEq ..).trans r.count⟩,
    ⟨fun _ mi=>(getEq ..).trans (k.first _ mi),fun _ mi=>(getEq ..).trans (k.last _ mi),
      fun _ mi _ mj=>(getEq ..).trans (k.bits _ mi _ mj)⟩⟩

theorem Light.restore (r : Light H sc inp s V M m R w K Q D₀)
    (fr : Keeps H G) : Light G sc inp s V M m R w K Q D₀:=by
  have a:=r.store
  apply r.banks _ (by rw [fr.main])
  refine ⟨?_,?_,by rw [fr.aux];exact a.aux,by rw [fr.main];exact a.main,a.norm,a.size⟩
  · unfold atReg;rw [fr.br];exact a.br
  unfold atReg;rw [fr.bw];exact a.bw

structure Weak (T : TensorBlocks.Table) (inp : Input F P) (sc : Scalars P) (s : Sheet F P)
    (name : Nat→Nat) (S : FiveStore.Store F) (X : Tape F) (H : File b)
    (n top : Nat) (Q : Slots) (V : Store) (M : Nat→Int) (D₀ : Nat→Nat) (m K : Nat) : Prop where
  en : Enabled T sc inp s
  dir : Directory b n (directory T inp.n) (physical inp.n) X s.line name
  model : WordField.Model s.line name top S
  small : top≤physical inp.n
  archive : kept (directory T inp.n) (physical inp.n) inp X
  narrow : 27≤X.ix (header T+1)
  bank : Light H sc inp s V M m (highRows inp) (highWidth inp) K Q D₀
  rows : tracks H.main 0 (physical inp.n) (number s.line.desk)
  live : Relay.Live H.main (physical inp.n) s.line.desk.s

theorem Weak.transfer (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (same : Same X Z) (sp : Small b t) (le : n≤t)
    (bank : Banks G m (highRows inp) (highWidth inp) K 16 M V) (gr : G.main .gram=H.main .gram) :
    Weak T inp sc s name S Z G t top Q V M D₀ m K :=by
  have lo:=r.dir.lo
  obtain ⟨ready,_,_,_,_,act⟩:=r.en.reached.authorized
  have names (i : Nat) (mi : i∈s.line.desk.shelf.axes) :=
    Nat.lt_of_lt_of_le (r.model.lt _ mi) r.small
  have dims:=WordAudit.sizes r.en.legal
  have len : s.line.desk.shelf.axes.length≤physical inp.n:=by
    have sz : s.line.desk.shelf.axes.length≤6*PortController.grand inp:=(ready.state.bounded act).2
    omega
  have bounds:=WordOrbit.Packed.high r.en.legal r.en.reached
  have d:=WordContactView.directory (Y:=Z) r.dir names bounds.2 len
    (fun i l _=>same i (by omega))
  have table : TripleTable G V M m (highRows inp) (highWidth inp) K:=
    ⟨bank.blocks,bank.width,bank.table,bank.main,bank.vb,bank.mb⟩
  refine ⟨r.en,raiseDir (T:=T) (u:=inp) (s:=s) d le sp,r.model,r.small,
    ⟨(same _ ?_).trans r.archive.1,(same _ ?_).trans r.archive.2⟩,
    ?_,r.bank.banks table gr,?_,⟨?_,?_,r.live.room⟩⟩
  · unfold Seal.slot;omega
  · unfold Seal.slot;omega
  · rw [same _ (by have:=StencilQuiet.low T;omega)];exact r.narrow
  · intro i mi;unfold get;rw [gr];exact r.rows i mi
  · intro i mi;unfold get;rw [gr];exact r.live.toTable i mi
  intro i mi;unfold Relay.parent Relay.key get;rw [gr];exact r.live.valid i mi

theorem Weak.restore (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (fr : Keeps H G) :
    Weak T inp sc s name S X G n top Q V M D₀ m K:=by
  refine ⟨r.en,r.dir,r.model,r.small,r.archive,r.narrow,r.bank.restore fr,?_,?_⟩
  · rw [fr.main];exact r.rows
  rw [fr.main];exact r.live


theorem Weak.ofFrame (r:FrameIn T inp sc s name S X H n top Q V M D₀ m K):
    Weak T inp sc s name S X H n top Q V M D₀ m K:=
  ⟨r.en,r.dir,r.model,r.small,r.archive,r.narrow,
    ⟨r.bank.store,r.bank.keys,r.bank.saved,r.bank.ordered,r.bank.mask⟩,r.rows,r.live⟩

#print axioms Weak.ofFrame
#print axioms Weak.restore
#print axioms Weak.transfer
end WordRAM.Native.Consult.Cross

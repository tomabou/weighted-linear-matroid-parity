import WordGiftRetain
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

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}

variable {resume : Nat}


variable {L₀ R₀ : Nat→Nat}

open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open FieldCPU.Gift.Restore (Registers)
variable {s' : Sheet F P} {Q' : Slots} {γ : Nat}

structure Stayed (s s' : Sheet F P) : Prop where
  book : s'.book=s.book
  left : s'.line.desk.shelf.B=s.line.desk.shelf.B
  right : s'.line.desk.shelf.N=s.line.desk.shelf.N
  wallet : s'.line.desk.s.origin=s.line.desk.s.origin
  price : s'.line.desk.s.g.h=s.line.desk.s.g.h
  axesEq : axes s'=axes s

theorem stays (meet : s.line.desk.meet=some (i,j))
    (act : arc s.line i j ≠ .fuse) : Stayed s (target s i j):=by
  generalize e : arc s.line i j=w
  have f : (target s i j).book=s.book:=by
    change s.book.next s.line=_
    simp only [Books.next,meet,Books.fuse]
    unfold arc at act e
    rw [e] at act ⊢
    cases w <;> first | rfl | contradiction
  cases w with
  | fuse=>contradiction
  | swing l c=>
    have g:=acting (rev:=true) (l:=l) (c:=c) e
    simp only [target,Sheet.next,g] at f ⊢
    exact ⟨f,rfl,rfl,rfl,rfl,rfl⟩
  | scrub l c=>
    have g:=acting (rev:=false) (l:=l) (c:=c) e
    simp only [target,Sheet.next,g] at f ⊢
    exact ⟨f,rfl,rfl,rfl,rfl,rfl⟩

theorem page (st : Persist H G) (h : Small b 66) (k : Nat) (sz : k≤66) (ne : k≠8) (i j : Nat) :
    get G.main .gram k i j=get H.main .gram k i j:=by
  have u : Small b (idx b i).val:=(idx b i).isLt
  have eq : idx b (idx b i).val=idx b i:=Fin.ext (idx_eq u)
  simpa only [get,eq] using st.pages _ (h.down sz) _ u (.inl ne) j

def Additional (sc : Scalars P) (inp : Input F P) (s s' : Sheet F P) (V : Store) (M : Nat→Int)
    (m : Nat) :=
  ∀i,s'.line.desk.s.g.role i=.plus→s.line.desk.s.g.role i≠.plus→
    ∃q,Gift.Restore.Entry sc inp V M m (highWidth inp) q
      (s.line.desk.s.g.h i-s.line.desk.s.origin)

theorem updated (k : Registers sc inp s V M Q m (highWidth inp))
    (u : Stayed s s') (add : Additional sc inp s s' V M m) :
    ∃Q',Q'.origin=Q.origin ∧ Registers sc inp s' V M Q' m (highWidth inp):=by
  classical
  have e (i : Nat) : ∃q,s'.line.desk.s.g.role i=.plus→
      Gift.Restore.Entry sc inp V M m (highWidth inp) q
        (s.line.desk.s.g.h i-s.line.desk.s.origin):=by
    by_cases pos : s.line.desk.s.g.role i=.plus
    · exact ⟨_,fun _=>k.sender ⟨i,pos⟩⟩
    by_cases active : s'.line.desk.s.g.role i=.plus
    · obtain ⟨q,z⟩:=add i active pos
      exact ⟨q,fun _=>z⟩
    exact ⟨0,fun t=>False.elim (active t)⟩
  choose f a using e
  refine ⟨{Q with sender:=f},rfl,⟨?_,?_⟩⟩
  · rw [u.wallet];exact k.orig
  intro i;rw [u.wallet,u.price];exact a i i.property

theorem moved (z : Prepared T inp sc s name S X H G n top Q V M D₀ m K i j)
    (h : Hold G J) (d : Persist J L)
    (u : Stayed s s') (add : Additional sc inp s s' V M m)
    (tab : TripleTable L V M m (highRows inp) (highWidth inp) K) :
    ∃Q',Q'.origin=Q.origin ∧ Pads L sc inp s' V M m (highRows inp) (highWidth inp) K Q' D₀:=by
  have p:=z.live.bank
  obtain ⟨Q',eq,reg⟩:=updated p.keys u add
  have pg (k : Nat) (sz : k≤66) (ne : k≠8) (a b : Nat) :
      get L.main .gram k a b=get G.main .gram k a b:=by
    rw [page d z.act.const.space _ sz ne,h.main]
  refine ⟨Q',eq,⟨tab,reg,?_,?_,?_,?_,?_⟩⟩
  · rw [pg _ (by decide) (by decide),eq];exact p.saved
  · rw [u.axesEq]
    exact fun i m=>(pg _ (by decide) (by decide) _ _).trans (p.ptr i m)
  · rw [u.axesEq,u.book];exact p.prices
  · unfold Salary.Roster.Journal.Placed
    rw [u.book,u.left,u.right]
    exact ⟨fun j mj=>(pg _ (by decide) (by decide) _ _).trans (p.ordered.left j mj),
      fun j mj=>(pg _ (by decide) (by decide) _ _).trans (p.ordered.right j mj),
      fun j mj=>(pg _ (by decide) (by decide) _ _).trans (p.ordered.keys j mj),
      (pg _ (by decide) (by decide) _ _).trans p.ordered.count⟩
  rw [u.book]
  exact ⟨fun k mk=>(pg _ (by decide) (by decide) _ _).trans (p.mask.first k mk),
    fun k mk=>(pg _ (by decide) (by decide) _ _).trans (p.mask.last k mk),
    fun k mk i mi=>(pg _ (by decide) (by decide) _ _).trans (p.mask.bits k mk i mi)⟩


def Latent (sc : Scalars P) (inp : Input F P) (s : Sheet F P) (V : Store) (M : Nat→Int)
    (m : Nat) (i j : Nat) :=
  ∀d r,arc s.line i j=.swing d r→∀l,s.line.desk.s.g.block l=s.line.desk.s.g.block d→
    s.line.desk.s.candidate l=true→l≠d→l≠s.line.desk.s.entry d→
    ∃q,Gift.Restore.Entry sc inp V M m (highWidth inp) q
      (s.line.desk.s.g.h l-s.line.desk.s.origin)

theorem swingTags (z : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (direct : arc s.line i j ≠ .fuse)
    (supply : Latent sc inp s V M m i j) : Additional sc inp s (target s i j) V M m:=by
  intro l on off
  have st:=z.en.reached.authorized.1.state.mounted.st
  have g:=st.armed.ready.live
  have f:=g.routed st.armed.ready.active meet (g.forkRead meet same)
  change Desk.Admissible _ _ _ (arc s.line i j) at f
  change (s.line.joining i j).desk.s.g.role l=.plus at on
  cases eq:arc s.line i j with
  | fuse=>contradiction
  | scrub d r=>
    rw [acting (rev:=false) (l:=d) (c:=r) eq] at on
    exact False.elim (off on)
  | swing d r=>
    rw [acting (rev:=true) (l:=d) (c:=r) eq] at on
    change (s.line.desk.s.reorient d).g.role l=.plus at on
    rw [eq] at f
    cases f with
    | swing tr _ _=>
      by_cases gate : l=s.line.desk.s.entry d
      · rw [gate,tr.equal]
        exact ⟨_,z.bank.keys.sender ⟨d,tr.sends⟩⟩
      simp only [Book.reorient] at on
      split at on
      next h=>
        split at on
        next u=>exact supply d r eq l h u.1 u.2 gate
        contradiction
      contradiction

#print axioms stays
#print axioms moved
#print axioms swingTags
end Flow
end WordRAM.Native.Consult.Track

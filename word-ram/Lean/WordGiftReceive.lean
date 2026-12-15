import WordGiftNative
import WordFieldSeedBegin
import WordFieldDirectLedger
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

variable {B : File b} {limit : Nat} 

variable {suffix : List Code}

open Bias.Account (Ledger)
open Bias.Account.Seeds (Kept)
open Low32.Salary.Gather (desc)
open PortController (grand)
variable {V' : Store} {M' : Nat→Int} {E₄ : File b}

def realSlots (Q : Slots) (E : File b) : Slots :=
  {Q with sender:=fun i=>(get E.main .gram 13 (i+1) 1).natAbs}

theorem shiftedEntry {p : ParityPrice.Lex P} {i : Nat}
    (v : Gift.Restore.Entry sc inp V M m w i p) (up : m≤γ)
    (extension : ∀t<m,V' t=V t ∧ M' t=M t) :
    Gift.Restore.Entry sc inp V' M' γ w i p:=by
  obtain ⟨a,d⟩:=extension i v.live
  exact ⟨Nat.lt_of_lt_of_le v.live up,by rw [d];exact v.main,by rw [a];exact v.aux⟩

theorem senderRows (p : Pads H sc inp s V M m R (highWidth inp) K Q D₀)
    (u : Stayed s s') (up : m≤γ) (extension : ∀t<m,V' t=V t ∧ M' t=M t)
    (ledger : Ledger E₄ sc inp s' V' M' (desc (highWidth inp) (grand inp)) γ []) :
    Registers sc inp s' V' M' (realSlots Q E₄) γ (highWidth inp):=by
  refine ⟨?_,?_⟩
  · rw [u.wallet];exact shiftedEntry p.keys.orig up extension
  intro i
  obtain ⟨q,eq,h⟩:=(ledger.send i i.property (by simp)).1
  simp only [realSlots,eq,Int.natAbs_natCast]
  exact h.toResident

theorem untouched (h : Hold G J) (d : Persist J B) (q : Kept B E₄)
    (sz : Small b 66) (k : Nat) (a : k≤66) (v : k≠8) (i j : Nat)
    (f : k≠13 ∨ i=0 ∨ j=0) :
    get E₄.main .gram k i j=get G.main .gram k i j:=by
  have u : Small b (idx b i).val:=(idx b i).isLt
  have w : Small b (idx b j).val:=(idx b j).isLt
  have ix : idx b (idx b i).val=idx b i:=Fin.ext (idx_eq u)
  have jx : idx b (idx b j).val=idx b j:=Fin.ext (idx_eq w)
  have zz : (idx b 0).val=0:=idx_eq small_zero
  have keep:=q k (sz.down a) _ u _ w (by rcases f with e|e|e; exact .inl e; rw [e,zz];omega; rw [e,zz];omega)
  have g : get E₄.main .gram k i j=get B.main .gram k i j:=by
    simpa only [get,ix,jx] using keep
  rw [g,page d sz k a v,h.main]

theorem gained (z : Prepared T inp sc s name S X H G n top Q V M D₀ m K i j)
    (h : Hold G J) (d : Persist J B)
    (u : Stayed s s') (up : m≤γ) (extension : ∀t<m,V' t=V t ∧ M' t=M t)
    (ledger : Ledger E₄ sc inp s' V' M' (desc (highWidth inp) (grand inp)) γ [])
    (q : Kept B E₄)
    (tab : TripleTable E₄ V' M' γ (highRows inp) (highWidth inp) K) :
    Pads E₄ sc inp s' V' M' γ (highRows inp) (highWidth inp) K (realSlots Q E₄) D₀:=by
  have p:=z.live.bank
  have pg (k : Nat) (sz : k≤66) (ne : k≠8) (e : k≠13) (a b : Nat) :
      get E₄.main .gram k a b=get G.main .gram k a b:=untouched h d q z.act.const.space k sz ne a b (.inl e)
  refine ⟨tab,senderRows p u up extension ledger,?_,?_,?_,?_,?_⟩
  · rw [untouched h d q z.act.const.space 13 (by decide) (by decide) 0 1 (by decide)];exact p.saved
  · rw [u.axesEq]
    intro i mi
    exact (untouched h d q z.act.const.space 13 (by decide) (by decide) (i+1) 0 (.inr (.inr rfl))).trans (p.ptr i mi)
  · rw [u.axesEq,u.book]
    exact fun i mi=>shiftedEntry (p.prices _ mi) up extension
  · unfold Salary.Roster.Journal.Placed
    rw [u.book,u.left,u.right]
    exact ⟨fun j mj=>(pg _ (by decide) (by decide) (by decide) _ _).trans (p.ordered.left j mj),
      fun j mj=>(pg _ (by decide) (by decide) (by decide) _ _).trans (p.ordered.right j mj),
      fun j mj=>(pg _ (by decide) (by decide) (by decide) _ _).trans (p.ordered.keys j mj),
      (pg _ (by decide) (by decide) (by decide) _ _).trans p.ordered.count⟩
  rw [u.book]
  exact ⟨fun k mk=>(pg _ (by decide) (by decide) (by decide) _ _).trans (p.mask.first k mk),
    fun k mk=>(pg _ (by decide) (by decide) (by decide) _ _).trans (p.mask.last k mk),
    fun k mk i mi=>(pg _ (by decide) (by decide) (by decide) _ _).trans (p.mask.bits k mk i mi)⟩




structure Receive (T : TensorBlocks.Table) (inp : Input F P) (sc : Scalars P) (s : Sheet F P)
    (name : Nat→Nat) (U : FiveStore.Store F) (Z : Tape F) (H B : File b)
    (limit top : Nat) (Q : Slots) (V : Store) (M : Nat→Int) (D₀ : Nat→Nat) (m K : Nat) : Prop where
  mark : Marker.Stored B.main s.line
  high : ∀j, Small b j → j≠8 → ∀x y,get B.main .gram j x y=get H.main .gram j x y
  next : ∀(E : File b) (V' : Store) (M' : Nat→Int) (γ : Nat),
    m≤γ → (∀t<m,V' t=V t ∧ M' t=M t) →
    Ledger E sc inp s V' M' (desc (highWidth inp) (grand inp)) γ [] → Kept B E →
    TripleTable E V' M' γ (highRows inp) (highWidth inp) K →
    FrameIn T inp sc s name U Z E limit top (realSlots Q E) V' M' D₀ γ K

theorem only8 (q : Kept B E₄) (sm : Small b 66) (j : Nat) (sj : Small b j) (i : Nat) :
    get E₄.main .gram 8 j i=get B.main .gram 8 j i:=by
  have a : Small b (idx b i).val:=(idx b i).isLt
  have eq : idx b (idx b i).val=idx b i:=Fin.ext (idx_eq a)
  simpa only [get,eq] using q 8 (sm.down (by decide)) j sj _ a (.inl (by decide))

theorem keptFlags (g : Flags B.main N A₀) (q : Kept B E₄) (sm : Small b 66) :
    Flags E₄.main N A₀:=by
  have e:=only8 q sm
  refine ⟨fun i mi=>(e 0 (sm.down (by decide)) _).trans (g.rows i mi),⟨?_,?_,g.active.room⟩,?_,
    liftRole g.role (fun p _ hi=>e p (sm.down (by omega)))⟩
  · intro k sk;rw [e 4 (sm.down (by decide))];exact g.active.toTable k sk
  · intro i mi;unfold Relay.parent Relay.key;rw [e 4 (sm.down (by decide))];exact g.active.valid i mi
  intro i mi;unfold Entry.view;rw [e 19 (sm.down (by decide))];exact g.gate i mi

theorem accept (z : Prepared T inp sc s name S X H G n top Q V M D₀ m K i j)
    (h : Hold G J) (d : Persist J B) (meet : s.line.desk.meet=some (i,j))
    (no : arc s.line i j ≠ .fuse)
    (r : NextOn T inp sc (target s i j) name U Z B limit top V M m K C x prog resume L₀ R₀ N) :
    Receive T inp sc (target s i j) name U Z H B limit top Q V M D₀ m K:=by
  have sm:=z.act.const.space
  refine ⟨?_,?_,?_⟩
  · have a : Marker.Stored B.main s.line:=by
      intro i mi
      rw [d.pages 8 (sm.down (by decide)) 18 (sm.down (by decide)) (by decide),h.main]
      exact z.mark _ mi
    simp only [target,Sheet.next,←Frontline.sameFuse,Frontline.fuseAt]
    change Marker.Stored _ ⟨(arc s.line i j).apply _ _ _ _,(arc s.line i j).next _ _ _ _,_⟩
    cases eq:arc s.line i j with
    | fuse=>contradiction
    | swing | scrub=>exact fun i mi=>a i mi
  · intro j sj ne x y
    have u : Small b (idx b x).val:=(idx b x).isLt
    have eq : idx b (idx b x).val=idx b x:=Fin.ext (idx_eq u)
    have t:=d.pages j sj _ u (.inl ne) y
    rw [h.main,z.pages j sj _ u (.inl ne)] at t
    simpa only [get,eq] using t
  intro E V' M' γ le ext led kept tab
  have f:=keptFlags r.roles kept sm
  exact ⟨r.fresh,r.pane,r.field,r.small,r.archive,r.narrow,
    gained z h d (stays meet no) le ext led kept tab,f.rows,f.active⟩

#print axioms accept
end Flow
end WordRAM.Native.Consult.Track

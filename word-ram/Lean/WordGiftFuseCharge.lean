import WordGiftFuse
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


open Cross (Weak Light)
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


namespace Fuse
open PortChart.Exit (latch)
open PortChart.Exit.Sweeper
open PortChart.Exit.Chronicle (reward Priced)
open WordField (birth detach)
open WordOrbit.Address (fresh advance)
open PortController (grand)
open WordOrbit.Stamp (Birth)
variable {D₁ E₅ : PortLedger.Record} {cut : Cutout} {g : Birth F P}
set_option maxHeartbeats 900000

structure Charge (s : Sheet F P) (i j r : Nat) (name : Nat→Nat) (top N : Nat)
    (D₁ E₅ : PortLedger.Record) : Prop where
  stem : s.line.desk.s.before (cell s.line i j)=some r
  safe : Safe s.line (s.line.joining i j) (spec (plan s.line i j r))
  action : Change s.line (s.line.joining i j) (plan s.line i j r) (priceAt s.line i j)
  agree : Agree s.line (s.line.joining i j) name (next s i j name top) top (top+2)
  fit : WordField.Painter.Fits (s.line.joining i j) (next s i j name top) N
    (spec (plan s.line i j r)) (.attach (revAt s.line r)) top (s.line.desk.s.tipKey (cell s.line i j))
  active : ∀l∈priceAt s.line i j,live s.line l
  space : top+2≤N
  loss : 2*(priceAt s.line i j).length+reward D₁≤reward E₅
  names : next s i j name top (row s.line r)=top ∧ next s i j name top (col s.line r)=top+1

theorem patternAt (v : Indexed src name top)
    (agr : Agree src (src.joining i j) name Ω top (top+2))
    (a : arc src i j=.fuse) (space : top+2≤N)
    (h : src.desk.s.Plan (cell src i j) src.desk.vacant (src.desk.vacant+1)) :
    WordField.Painter.Fits (src.joining i j) Ω N
      (spec (plan src i j r)) (.attach (revAt src r)) top (src.desk.s.tipKey (cell src i j)):=by
  rw [hosted a] at agr ⊢
  unfold plan
  have fr:=src.desk.fresh (cell src i j)
  generalize revAt src r=rev
  refine ⟨⟨by cases rev <;>rfl,?_⟩,by cases rev <;>rfl,by cases rev <;>rfl⟩
  intro l ml
  have lo:=Nat.lt_of_lt_of_le (agr.lt l ml) space
  have eq:=WordField.Painter.inside v agr fr h ml
  change (card src i j).inside l=true ↔ _ at eq
  cases rev <;> cases k:(card src i j).inside l <;>
    simp [Job.mode,WordField.Painter.choose,spec,Nat.not_lt_of_ge (Nat.le_of_lt lo),←eq,k]

theorem charged (enabled : Enabled T sc inp s)
    (track : Tracked inp s D₁) (allocated : WordOrbit.Address.Room inp D₁ top)
    (idx : Indexed s.line name top)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (a : arc s.line i j=.fuse) :
    ∃r E,Debit enabled.reached.authorized.1 D₁ (target s i j) E .edit ∧
      WordOrbit.Address.Room inp E (top+2) ∧ Enabled T sc inp (target s i j) ∧
      Charge s i j r name top (physical inp.n) D₁ E:=by
  let rd:=enabled.reached.authorized.1
  have station:=rd.state.mounted.st
  have v:=station.armed.ready.live
  have tree:=v.forkRead meet same
  obtain ⟨r,stem⟩:=station.plain.normal v tree (v.found meet).2.2
  have e:s.line.desk.s.before (cell s.line i j)=some r:=stem
  have pair:=addition a e
  have fr:=s.line.desk.fresh (cell s.line i j)
  have pl:=v.book.plan (b:=v.family) rfl rfl tree (v.free fr)
  have step:s.line.next=some (s.line.joining i j):=by simp only [Frontline.next,meet,ite_eq_left same]
  obtain ⟨_,p⟩:=track
  obtain ⟨E,tag,act,level,ret,more,change,size,pay⟩:=p.nextPriced rd.state step
  have debit:Debit rd D₁ (target s i j) E .edit:=
    ⟨.edit step pay,⟨rd.state.next step,rd.shield.next rd.state step⟩,
    ⟨tag,act⟩,rd.state.nextBasis step,
    rd.state.nextDebit step act.ceiling level more change,
    Nat.le_of_eq level,ret,more,by dsimp [Bill.edit];omega⟩
  have fit:=allocated.next debit
  rw [pair] at fit
  have space:top+2≤physical inp.n:=
    (fit.bound debit.next).trans (by have:=WordAudit.sizes enabled.legal;omega)
  have alloc:WordOrbit.Address.Fits s name top:=⟨idx.lt,fun i u j v=>idx.inj i j u v⟩
  have ag:=WordField.link (y:=target s i j) alloc
  rw [pair] at ag
  have agree:Agree s.line (s.line.joining i j) name (next s i j name top) top (top+2):=ag
  refine ⟨r,E,debit,fit,(changed enabled step).1,e,?_,?_,agree,patternAt idx agree a space pl,
    WordField.Gate.liveDonors s.book station.escrow _,space,?_,slots a e name top⟩
  · have safe:=WordField.Gate.attachment (s:=s.line) (t:=s.line.desk.vacant)
      (d:=s.line.desk.vacant+1) v.unsealed tree fr pl
    rw [hosted a,←implanted e]
    unfold WordField.Gate.Can at safe
    change birth _ (card s.line i j)=_ ∨ _ at safe
    rw [implanted e] at safe
    exact (safe.resolve_left (by unfold plan;intro q;contradiction)).1
  · rw [hosted a,←implanted e]
    exact WordField.latchStep v.sparse fr pl
  unfold Books.next at pay
  rw [meet] at pay
  unfold arc at a
  change Priced s.line s.book (s.book.respond s.line.desk (s.line.desk.indexedFork i j)
    s.line.desk.vacant (s.line.desk.vacant+1)
      (s.line.desk.route s.line.mark (s.line.desk.indexedFork i j))) D₁ E at pay
  rw [a] at pay
  have ne : (s.book.folder s.line.desk (cell s.line i j) s.line.desk.vacant (s.line.desk.vacant+1)).cs≠s.book.cs:=by
    rw [Books.folder,e]
    simp [Books.attach]
  unfold Priced at pay
  split at pay
  · contradiction
  have u:=Evict.bound s.line.desk s.line.mark (s.line.desk.indexedFork i j)
  rw [pay _ _ meet]
  unfold priceAt cell;omega

#print axioms charged
end Fuse
end Flow
end WordRAM.Native.Consult.Track

import WordGiftDrive
import WordGaugeAwake
import WordGaugeLive
import WordGaugeEntryInit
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

structure Flags (Y : Mem b) (N : Nat) (A : Desk F P) : Prop where
  rows : tracks Y 0 N (number A)
  active : Relay.Live Y N A.s
  gate : Entry.Wired Y A.s
  role : Tint.Model Y N A

theorem liftRole (h : Tint.Model Y N A₀)
    (k : ∀p,15≤p→p≤17→∀x,get Y₀ .gram 8 p x=get Y .gram 8 p x) :
    Tint.Model Y₀ N A₀:=by
  obtain ⟨f,m,v⟩:=h
  refine ⟨f,fun i hi=>?_,v⟩
  unfold Accept
  simp only [k 15 (by decide) (by decide),k 16 (by decide) (by decide),k 17 (by decide) (by decide)]
  exact m _ hi

theorem slide (g : Flags Y N A₀) (c : Const ρ) (len : atReg ρ .terms N)
    (child : atReg ρ .ti i) (prev : atReg ρ .tj (A₀.s.entry i))
    (hi : i<N) (send : A₀.s.g.role i=.plus)
    (small : ∀x,A₀.s.g.role x=.plus→x∈A₀.shelf.axes ∧ x<N) :
    ∃Y₀,Exec Y ρ Relay.shift Y₀ (4+N*149) ∧ Chrono.Frame Y Y₀ 8 4 ∧
      Relay.Live Y₀ N (A₀.s.reorient i):=by
  obtain ⟨out,exec,fr,table,value⟩:=Relay.redirect c g.rows g.active.toTable len child prev
  have used : Used N A₀.s i (A₀.s.entry i) (Relay.parent out):=by
    intro j sj
    have mem:A₀.s.g.block j+1∈(List.range N).map (number A₀):=by
      obtain ⟨m,h⟩:=small j sj
      exact List.mem_map.mpr ⟨j,List.mem_range.mpr h,ite_eq_left m⟩
    have eq:=value _ (g.active.room j sj)
    simp only [Relay.result,List.contains_iff_mem.mpr mem,ite_true] at eq
    exact eq.trans (congrArg _ (g.active.valid j sj))
  refine ⟨out,exec,fr,table,WordOrbit.Parent.turn send hi _ used,?_⟩
  intro j sj
  change Small b (A₀.s.g.block j+1)
  by_cases h:A₀.s.g.block j=A₀.s.g.block i
  · rw [h];exact g.active.room _ send
  exact g.active.room _ (by simp only [Book.reorient,ite_eq_right h] at sj;exact sj)

def postCmd := Cmd.both Entry.setCmd (turn false).op

theorem post (g : Flags Y N A₀) (c : Const ρ)
    (len : atReg ρ .terms N) (blk : atReg ρ .blocks (A₀.s.g.block i+1:Nat))
    (arg : atReg ρ .ti i) (dup : atReg ρ .tj i)
    (fr : Chrono.Frame Y Y₀ 8 4) (m : Relay.Live Y₀ N (A₀.s.reorient i)) (l : Nat) :
    ∃Y₁ Y₂ t,Exec Y₀ ρ postCmd Y₂ t ∧ t≤63+N*(turn false).rate ∧
      Chrono.Frame Y₀ Y₁ 8 19 ∧ UpTo Y₁ Y₂ N ∧ Flags Y₂ N (A₀.swing i l):=by
  obtain ⟨o,set,r,w⟩:=Entry.put (h:=Y₀) c blk arg
  have a (p : Nat) (hp : p<19) (ne : p≠4) (j : Nat) :
      get o .gram 8 p j=get Y .gram 8 p j:=
    (r.gr 8 (c.space.down (by decide)) _ (c.space.down (by omega)) (by omega) j).trans
      (fr.gr 8 (c.space.down (by decide)) _ (c.space.down (by omega)) (by omega) j)
  have data:=liftRole (Y₀:=o) g.role (fun p lp up=>a p (by omega) (by omega))
  have rows : tracks o 0 N (number A₀):=fun j mj=>(a 0 (by decide) (by decide) j).trans (g.rows _ mj)
  obtain ⟨f,v,e⟩:=data
  obtain ⟨z,⟨d,op,fee⟩,fresh,roles⟩:=Tint.change c len (turning c len blk rows arg dup v false)
  have ke (p : Nat) (hp : p≤19) (ne : p<15 ∨ p>17) (j : Nat) :
      get z .gram 8 p j=get o .gram 8 p j:=
    fresh.gr 8 (c.space.down (by decide)) _ (c.space.down (by omega)) j (by omega)
  have ph (j : Nat) : get z .gram 8 4 j=get Y₀ .gram 8 4 j:=
    (ke 4 (by decide) (by decide) j).trans (r.gr _ (c.space.down (by decide)) _
      (c.space.down (by decide)) (by decide) j)
  have gate : Entry.Wired Y₀ A₀.s:=by
    intro j sj
    unfold Entry.view
    rw [fr.gr 8 (c.space.down (by decide)) 19 (c.space.down (by decide)) (by decide)]
    exact g.gate j sj
  refine ⟨o,z,_,.both set op,by omega,r,fresh,fun j mj=>(ke 0 (by decide) (by decide) j).trans
    (rows _ mj),⟨?_,?_,m.room⟩,?_,_,roles,?_⟩
  · intro j sj;rw [ph];exact m.toTable j sj
  · intro j sj;unfold Relay.parent Relay.key;rw [ph];exact m.valid j sj
  · intro j sj
    unfold Entry.view;rw [ke 19 (by decide) (by decide)]
    exact (w _ (m.room _ sj)).trans (Entry.turn gate _ sj)
  intro j mj
  change j∈A₀.shelf.axes at mj
  change _=read (A₀.s.reorient i) j
  rw [WordOrbit.Stamp.Color.direct]
  simp [Tint.replace,Tint.same,number,mj,e _ mj,Tint.eligible]


def target (s : Sheet F P) (i j : Nat) := s.next (s.line.joining i j)

theorem changed (e : Enabled T sc inp s) (step : s.line.next=some (s.line.joining i j)) :
    Enabled T sc inp (target s i j) ∧
    ∀(a:Ready sc inp s) (D:PortLedger.Record), Tracked inp s D →
      ∃E,a.step=some (target s i j) ∧ Debit a D (target s i j) E .edit:=by
  refine ⟨e.move (e.reached.authorized.1.stepEdit step),?_⟩
  intro a D t
  obtain ⟨_,ac⟩:=t
  obtain ⟨E,paid⟩:=a.edited ac step
  exact ⟨E,a.stepEdit step,paid⟩

#print axioms changed
#print axioms post
#print axioms slide
end Flow
end WordRAM.Native.Consult.Track

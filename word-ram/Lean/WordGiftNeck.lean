import WordGiftNative
import WordGaugeLaunch
import PortChartEnvelope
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

namespace Neck
open WordOrbit.Stamp (Birth)
open WordOrbit.Stamp.Arm
variable {g : Birth F P} {A : Units g.desk.s.g Nat} {xx yy : List Nat}
  {h : Mem b}

/-- A path of positive senders still within the cut. The step count is
the number of strict parent transitions left before the old neck. -/
inductive Flight (g : Birth F P) : Nat → Nat → Prop
  | start : Flight g g.fork.neck 0
  | up {j i n : Nat} (p : Flight g i n) (s : g.desk.s.g.role j=.plus)
      (inside : g.desk.s.g.block j∈Chrono.keys g) (a : g.desk.s.prev (g.desk.s.g.block j)=some i) :
      Flight g j (n+1)

theorem route (v : Double.Valid N g A) (w : Way A i xx j)
    (p : Flight g i k) (inside : ∀x∈xx,g.desk.s.g.block x∈Chrono.keys g) :
    Flight g j (k+xx.length):=by
  induction w generalizing k with
  | last=>exact p
  | @next a b bs x s e _ ih=>
    have u:=Flight.up p s (inside b List.mem_cons_self) (v.prev ▸ e)
    rw [List.length_cons,show k+(bs.length+1)=k+1+bs.length by omega]
    exact ih u (fun _ h=>inside _ (List.mem_cons_of_mem _ h))

theorem lastElt (w : Way A i xx j) (pos : xx≠[]) : xx.reverse.headD 0=j:=by
  induction w with
  | last=>contradiction
  | @next a b bs x _ _ w ih=>
    cases bs with
    | nil=>cases w;rfl
    | cons d ds=>
      rw [List.reverse_cons]
      have q:=ih (by simp)
      generalize l:(d::ds).reverse=xs at q ⊢
      cases xs with
      | nil=>simp at l
      | cons=>exact q

theorem leftBound (v : Double.Valid N g A) (w : Way A g.fork.neck xx j)
    (tree : Fork A i l g.fork) : xx.length<N:=by
  have u:=simple w
  have nod : (g.fork.neck::xx).Nodup:=by
    have qq : g.desk.s.g.block g.fork.neck ∉ xx.map g.desk.s.g.block:=by
      intro m;exact Nat.lt_irrefl _ (higherThan w m)
    apply List.Nodup.of_map g.desk.s.g.block
    exact List.nodup_cons.mpr ⟨qq,u⟩
  have h : g.fork.neck::xx ⊆ List.range N:=by
    intro x mx
    apply List.mem_range.mpr
    apply v.scope _ (v.live _ ?_)
    rcases List.mem_cons.mp mx with rfl|m
    · exact tree.root.1
    exact pointOn w m
  have t:=List.Nodup.length_le_of_subset nod h
  rw [List.length_cons,List.length_range] at t;omega

def pick (g : Birth F P) (i j : Nat) := if Chrono.touched g i then i else j
def leader (g : Birth F P) (i j : Nat) := if Chrono.touched g i then g.fork.neck else j

theorem fromNeck (v : Double.Valid N g A) (w : Way A g.fork.neck xx j)
    (inside : ∀x∈xx,g.desk.s.g.block x∈Chrono.keys g) : Flight g j xx.length:=by
  simpa only [Nat.zero_add] using route v w .start inside

theorem choose (v : Double.Valid N g A) (tree : Fork A i j g.fork) :
    (∃n<N, Flight g (pick g i j) n) ∧
    g.desk.s.tipKey g.fork=g.desk.s.g.block (leader g i j):=by
  have ml : i∈g.desk.shelf.axes:=v.live _ (ParitySenderTrack.finish tree.left)
  have leg := tree.left
  have alt := tree.right
  by_cases eq : g.fork.i=g.fork.j
  · cases left : g.fork.xs with
    | nil=>
      rw [left] at leg
      cases leg
      have no : Chrono.touched g g.fork.i=false:=by
        have out : g.desk.s.g.block g.fork.i∉(g.fork.xs++g.fork.ys.reverse).map g.desk.s.g.block:=
          fun m=>Nat.lt_irrefl _ (tree.above _ m)
        simp only [Chrono.touched,Chrono.keys,Cutout.keys,ite_eq_left eq,out,decide_false,
          and_false]
      have pos:=tree.nonempty;rw [left] at pos
      have last:=lastElt alt (by intro h;rw [h] at pos;contradiction)
      cases rt:g.fork.ys with
      | nil=>rw [rt] at pos;contradiction
      | cons b bs=>
        rw [rt] at alt
        cases alt with
        | next s p w=>
          have l : g.fork.neck=b:=by simp only [Cutout.neck,ite_eq_left eq,left,rt];rfl
          rw [←l] at w
          rw [pick,leader,no,ite_eq_right (by decide : ¬ false=true),ite_eq_right (by decide : ¬ false=true)]
          refine ⟨⟨_,leftBound v w tree,fromNeck v w ?_⟩,?_⟩
          · intro x mx;simp only [Chrono.keys,Cutout.keys,ite_eq_left eq,left,rt,List.nil_append,List.map_reverse,List.mem_reverse]
            exact List.mem_map.mpr ⟨x,List.mem_cons_of_mem _ mx,rfl⟩
          have lst : g.fork.ys.reverse≠[]:=by simp [rt]
          simp only [Book.tipKey,Cutout.leader,Cutout.keys,ite_eq_left eq,left,List.nil_append]
          cases rev:g.fork.ys.reverse with
          | nil=>contradiction
          | cons b bs=>rw [rev] at last;exact congrArg _ last
    | cons b bs=>
      rw [left] at leg
      cases leg with
      | next s p w=>
        have neck : g.fork.neck=b:=by simp only [Cutout.neck,ite_eq_left eq,left];rfl
        have selected : Chrono.touched g i=true:=by
          have a:=endpoint w
          simp only [Chrono.touched,decide_eq_true_eq,Chrono.keys,Cutout.keys,ite_eq_left eq,left,List.map_append,
            List.map_cons,List.mem_append,List.mem_cons]
          exact ⟨ml,.inl (a.imp (congrArg _) id)⟩
        rw [←neck] at w
        rw [pick,leader,ite_eq_left selected,ite_eq_left selected]
        refine ⟨⟨_,leftBound v w tree,fromNeck v w ?_⟩,?_⟩
        · intro x mx
          simp only [Chrono.keys,Cutout.keys,ite_eq_left eq,left,List.map_append,List.mem_append]
          exact .inl (List.mem_map.mpr ⟨x,List.mem_cons_of_mem _ mx,rfl⟩)
        simp [Book.tipKey,Cutout.leader,Cutout.keys,eq,left,neck]
  have neck : g.fork.neck=g.fork.i:=ite_eq_right eq
  have selected : Chrono.touched g i=true:=by
    simp only [Chrono.touched,decide_eq_true_eq,Chrono.keys,Cutout.keys,ite_eq_right eq,List.map_append,
      List.mem_append,List.mem_cons]
    exact ⟨ml,(endpoint leg).imp (congrArg _) Or.inl⟩
  rw [←neck] at leg
  rw [pick,leader,ite_eq_left selected,ite_eq_left selected]
  refine ⟨⟨_,leftBound v leg tree,fromNeck v leg ?_⟩,?_⟩
  · intro x mx
    simp only [Chrono.keys,Cutout.keys,ite_eq_right eq,List.map_append,List.mem_cons,List.mem_append]
    exact .inr (.inl (List.mem_map.mpr ⟨x,mx,rfl⟩))
  simp [Book.tipKey,Cutout.leader,Cutout.keys,eq,neck]

#print axioms choose
end Neck
end Flow
end WordRAM.Native.Consult.Track

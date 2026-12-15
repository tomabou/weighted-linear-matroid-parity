import WordGiftForfeit
import WordSalaryGather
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

variable {S₀ : Shelf F}

namespace Counter
def total : Expr := .add (.reg .ti) (.reg .tj)
def cap : Expr := .add total (.add (.reg .inner) (.reg .inner))
def set (i:Int) (expr:Expr) := Cmd.store .gram (lit 13) .zero (lit i) expr
def first := Cmd.both (set 8 total) (.both (set 7 (.reg .ti)) (set 6 cap))
def at6 : Expr := .load .gram (lit 13) .zero (lit 6)
def advanceAt := set 6 (.add at6 (lit 2))
def replaceAt (Y:Mem b) (k n:Nat) := WordRAM.put Y .gram 13 0 k n
def nextAt (Y:Mem b) (n:Nat):=replaceAt Y 6 n
def startAt (Y:Mem b) (s:Sheet F P):=
  nextAt (replaceAt (replaceAt Y 8 (s.line.desk.shelf.B.length+s.line.desk.shelf.N.length))
    7 s.line.desk.shelf.B.length) (axes s).length
structure Numbers (h:Mem b) (s:Sheet F P) (top:Nat) :Prop where
  topAt : get h .gram 13 0 6=top
  basis : get h .gram 13 0 7=s.line.desk.shelf.B.length
  reals : get h .gram 13 0 8=(s.line.desk.shelf.B.length+s.line.desk.shelf.N.length:Nat)

structure Frame (h y:Mem b) :Prop where
  same : ∀p i j, (idx b p).val≠13 ∨ (idx b i).val≠0 ∨
    (idx b j).val<6 ∨ 8<(idx b j).val→get y .gram p i j=get h .gram p i j
  other : ∀a,a≠.gram→y a=h a

theorem count (ok : Ready sc inp s):
    s.line.desk.shelf.D.length=s.book.cs.length ∧
    s.line.desk.shelf.E.length=s.book.cs.length:=by
  have h:=ok.state.mounted.st.escrow.toNetwork
  rw [h.layout.1,h.layout.2]
  simp [Books.ds,ParityLayout.dr,ParityLayout.dc]

theorem full (ok : Ready sc inp s):
    (axes s).length=s.line.desk.shelf.B.length+s.line.desk.shelf.N.length+
      (s.book.cs.length+s.book.cs.length):=by
  simp only [axes,Shelf.axes,Shelf.rows,Shelf.cols,List.length_append,(count ok).1,(count ok).2]
  omega

theorem install (ok : Ready sc inp s)
    (a : Const H.env) (sm:Small b (axes s).length)
    (x : atReg H.env .ti s.line.desk.shelf.B.length)
    (y : atReg H.env .tj s.line.desk.shelf.N.length)
    (z : atReg H.env .inner s.book.cs.length)
    (space : Small b p) (site : prog.getD p (.ordinary .abort)=.execute false first):
    let K:=startAt H.main s
    Run C I prog (atPC σ H p) (.step (atPC σ {H with main:=K} (p+1))) 144 ∧
      Numbers K s (axes s).length ∧ Frame H.main K:=by
  intro K
  have eq:=full ok
  have totals : Small b (s.line.desk.shelf.B.length+s.line.desk.shelf.N.length):=
    sm.down (by omega)
  have z₂:Small b (s.book.cs.length+s.book.cs.length):=sm.down (by omega)
  let L:=replaceAt H.main 8 (s.line.desk.shelf.B.length+s.line.desk.shelf.N.length)
  let U:=replaceAt L 7 s.line.desk.shelf.B.length
  have t (h:Mem b):Eval h H.env total (s.line.desk.shelf.B.length+s.line.desk.shelf.N.length:Nat) 3:=by
    rw [Int.natCast_add]
    exact .add (var_read x) (var_read y) (by rw [←Int.natCast_add];exact nat_fits totals)
  have r : Eval U H.env cap (axes s).length 7:=by
    have k:Eval U H.env (.add (.reg .inner) (.reg .inner)) (s.book.cs.length+s.book.cs.length:Nat) 3:=by
      rw [Int.natCast_add]
      exact .add (var_read z) (var_read z) (by rw [←Int.natCast_add];exact nat_fits z₂)
    rw [eq,Int.natCast_add]
    exact .add (t _) k (by rw [←Int.natCast_add,←eq];exact nat_fits sm)
  have a₁:Exec H.main H.env (set 8 total) L 49:=
    .store (a.literal _ (by decide)) .zero (a.literal _ (by decide)) (t _)
  have a₂:Exec L H.env (set 7 (.reg .ti)) U 45:=
    .store (a.literal _ (by decide)) .zero (a.literal _ (by decide)) (var_read x)
  have a₃:Exec U H.env (set 6 cap) K 49:=
    .store (a.literal _ (by decide)) .zero (a.literal _ (by decide)) r
  have ex:Exec H.main H.env first K 143:=.both a₁ (.both a₂ a₃)
  refine ⟨.one (Salary.Gather.putMem space site ex),?_,?_⟩
  · have s₀:=a.space
    have f:=nat_fits sm
    have y:=nat_fits totals
    rw [Int.natCast_add] at y
    have w:=x.fit
    constructor <;> unfold K startAt nextAt replaceAt <;>
      simp only [read_put _ _ _ (s₀.down (by decide : 13≤66)) small_zero (s₀.down (by decide : 6≤66)) _ _ _ f,
        read_put _ _ _ (s₀.down (by decide : 13≤66)) small_zero (s₀.down (by decide : 7≤66)) _ _ _ f,
        read_put _ _ _ (s₀.down (by decide : 13≤66)) small_zero (s₀.down (by decide : 8≤66)) _ _ _ f]
    all_goals simp [read_put _ _ _ (s₀.down (by decide : 13≤66)) small_zero (s₀.down (by decide : 7≤66)) _ _ _ w,
        read_put _ _ _ (s₀.down (by decide : 13≤66)) small_zero (s₀.down (by decide : 8≤66)) _ _ _ w,
        read_put _ _ _ (s₀.down (by decide : 13≤66)) small_zero (s₀.down (by decide : 8≤66)) _ _ _ y]
  constructor
  · intro q i j h
    unfold K startAt nextAt replaceAt get WordRAM.put
    split_ifs <;> first | rfl | omega
  intro a ne
  funext i j k
  simp [K,startAt,nextAt,replaceAt,WordRAM.put,ne]
#print axioms install


theorem stable {h y:Mem b} {d:Nat} (ok : Ready sc inp s) (next : Ready sc inp s')
    (a:Numbers h s top)
    (keep : ∀k,7≤k→k≤8→get y .gram 13 0 k=get h .gram 13 0 k)
    (new : get y .gram 13 0 6=d):
    Numbers y s' d:=by
  have br (t:Sheet F P) (o:Ready sc inp t):t.line.desk.shelf.B.length=inp.m:=by
    simpa [Input.rows] using o.state.mounted.st.armed.ready.table.real.1
  have al (t:Sheet F P) (o:Ready sc inp t):
      t.line.desk.shelf.B.length+t.line.desk.shelf.N.length=2*grand inp:=by
    have e:(axes t).length=2*(grand inp+t.book.cs.length):=
      PortChart.Exit.RoundState.countAxes o.state.mounted.st o.state.even
    have k:=full o
    omega
  refine ⟨new,?_,?_⟩
  · rw [keep _ (by decide) (by decide),a.basis,br _ ok,br _ next]
  rw [keep _ (by decide) (by decide),a.reals,al _ ok,al _ next]

theorem increment (ok : Ready sc inp s) (post : Ready sc inp s')
    (a : Const H.env) (sm:Small b (top+2)) (old : Numbers H.main s top)
    (space : Small b p) (site : prog.getD p (.ordinary .abort)=.execute false advanceAt):
    let K:=nextAt H.main (top+2)
    Run C I prog (atPC σ H p) (.step (atPC σ {H with main:=K} (p+1))) 91 ∧
      Numbers K s' (top+2) ∧ Frame H.main K:=by
  intro K
  have u : Eval H.main H.env at6 top 42:=by
    rw [←old.topAt]
    exact .load (a.literal _ (by decide)) .zero (a.literal _ (by decide))
  have v : Eval H.main H.env (.add at6 (lit 2)) (top+2:Nat) 48:=by
    rw [Int.natCast_add]
    exact .add u (a.literal _ (by decide)) (nat_fits sm)
  have e : Exec H.main H.env advanceAt K 90:=
    .store (a.literal _ (by decide)) .zero (a.literal _ (by decide)) v
  refine ⟨.one (Salary.Gather.putMem space site e),stable ok post old ?_ ?_,?_⟩
  · intro k lo hi
    rw [show K=WordRAM.put H.main .gram 13 0 6 (top+2:Nat) from rfl,
      read_put _ _ _ (a.space.down (by decide)) small_zero (a.space.down (by omega)) _ _ _ (nat_fits sm)]
    exact ite_eq_right (by omega)
  · unfold K nextAt replaceAt
    rw [read_put _ _ _ (a.space.down (by decide)) small_zero (a.space.down (by decide)) _ _ _ (nat_fits sm)]
    rfl
  constructor
  · intro q i j h
    unfold K nextAt replaceAt get WordRAM.put
    split_ifs <;> first | rfl | omega
  intro a ne
  funext i j k
  simp [K,nextAt,replaceAt,WordRAM.put,ne]
#print axioms increment
end Counter

end Fuse
end Flow
end WordRAM.Native.Consult.Track


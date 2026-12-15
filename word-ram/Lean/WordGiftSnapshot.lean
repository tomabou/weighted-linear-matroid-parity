import WordGiftStanding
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


namespace Grow
open Bias (Focused)
open Bias.Account (Ledger Seen)
open Bias.Account.Seeds (Kept)
open Bias.Account.Rise (Layout Provider)
open Tint.Photo (Taken Archive)
open PortController (grand)

open Low32.Salary.Gather (desc)
open WordClockMin (role)
variable {u₀ : Sheet F P} {buf : Nat→Nat→Int} {tag ctr : Nat→Nat}
  {V' : Store} {M' : Nat→Int} {E₄ : File b}
  {D₁ E₅ : PortLedger.Record} {rd : Ready sc inp s}
  {W billMax maxRows : Nat}
set_option maxHeartbeats 650000
set_option maxRecDepth 5300

open Reentry (ReadyFile)

open WordBootCursor (write_read)
variable {tail : List Code}

open Low32.Chrono.Tint.Photo (photograph)
variable {h₀ h₁ : Mem b}

def lens := Expr.test (Chrono.readAt 0) .zero (.reg .labels)
def develop := Cmd.loop .inner (.reg .terms)
  (.store .gram (lit 8) (lit 3) (.reg .inner) lens)

theorem visible (c : Const ρ) (len : atReg ρ .terms N) (r : tracks h₀ 0 N (number A₀)) :
    ∃y,Exec h₀ ρ develop y (4+N*51) ∧ Chrono.Frame h₀ y 8 3 ∧ Present y N A₀.shelf.axes:=by
  apply GaugeClass.loop (c:=48) len (fun j y=>Chrono.Frame h₀ y 8 3 ∧
    ∀i<j,get y .gram 8 3 i=if i∈A₀.shelf.axes then 1 else 0) ⟨.id,by simp⟩
  intro i mi y a
  have cc : Const (WordRAM.bind ρ .inner i):=⟨c.one,c.neg,c.space⟩
  have si:=len.small.down (Nat.le_of_lt mi)
  have idx : atReg (WordRAM.bind ρ .inner i) .inner i:=one_bound si
  have rows : tracks y 0 N (number A₀):=fun j hj=>
    (a.1.gr 8 (c.space.down (by decide)) 0 small_zero (by decide) j).trans (r _ hj)
  have read :=(trackRead cc rows mi idx (by decide)).1
  let z : Int := if i∈A₀.shelf.axes then 1 else 0
  have val : Eval y (WordRAM.bind ρ .inner i) lens z 22:=by
    unfold z;rw [number] at read
    split
    next m=>rw [ite_eq_left m] at read;exact .no read (by omega) (var_read cc.one)
    next m=>rw [ite_eq_right m] at read;exact .yes read .zero
  have fit : Fits b z:=by unfold z;split <;> exact c.fits (by decide)
  refine ⟨_,.store (cc.literal _ (by decide)) (cc.literal _ (by decide))
    (var_read idx) val,a.1.put _ _,?_⟩
  intro j mj
  rw [read_put _ _ _ (c.space.down (by decide)) (c.space.down (by decide))
    (len.small.down (by omega)) _ _ _ fit]
  by_cases x : j=i
  · subst j;simp [z]
  rw [ite_eq_right (by omega)];exact a.2 _ (by omega)

theorem preserveFlags (v : Flags h₀ N A₀)
    (p : ∀k,k≤19→k≠3→∀i,get h₁ .gram 8 k i=get h₀ .gram 8 k i) :
    Flags h₁ N A₀:=by
  refine ⟨fun i mi=>(p 0 (by decide) (by decide) _).trans (v.rows i mi),
    ⟨?_,?_,v.active.room⟩,?_,liftRole v.role (fun j _ hi=>p j (by omega) (by omega))⟩
  · intro i mi;rw [p 4 (by decide) (by decide)];exact v.active.toTable i mi
  · intro i mi;unfold Relay.parent Relay.key;rw [p 4 (by decide) (by decide)]
    exact v.active.valid i mi
  intro i mi;unfold Entry.view;rw [p 19 (by decide) (by decide)];exact v.gate i mi


def savedHead := Cmd.store .gram (lit 13) .zero (lit 5) (.reg .hit)
def exposure := Cmd.both savedHead develop
def programAt : List Code :=
  [.capture .terms (.reg 1),.execute false exposure,.execute false photograph]

structure View (h y : Mem b) : Prop where
  safe : ∀p,Small b p→p≠28→p≠13→p≠8→∀i j,get y .gram p i j=get h .gram p i j
  high : ∀k,k≤4→∀i,get y .gram 13 i k=get h .gram 13 i k
  active : ∀j,j≤33→j≠3→∀k,get y .gram 8 j k=get h .gram 8 j k
  other : ∀a,a≠.gram→y a=h a

theorem View.lift (v : View h₀ h₁) (f : Photo.Safe h₁ Y) (sm : Small b 66) :
    View h₀ Y:=by
  have g (p : Nat) (sp : Small b p) (ne : p≠28) (i j : Nat) :
      get Y .gram p i j=get h₁ .gram p i j:=by
    have t : Small b (idx b i).val:=(idx b i).isLt
    have eq : idx b (idx b i).val=idx b i:=Fin.ext (idx_eq t)
    simpa only [get,eq] using f.gr p sp _ t ne j
  exact ⟨fun p sp ne np nr i j=>(g p sp ne i j).trans (v.safe p sp ne np nr i j),
    fun k l i=>(g _ (sm.down (by decide : 13≤66)) (by decide) i k).trans (v.high k l i),
    fun k l ne i=>(g _ (sm.down (by decide : 8≤66)) (by decide) k i).trans (v.active k l ne i),
    fun a ne=>(f.other _ ne).trans (v.other _ ne)⟩

theorem expose (cfg : ReadyFile H m) (len : atReg H.env .terms N)
    (r : tracks H.main 0 N (number A₀)) :
    ∃Y,Exec H.main H.env exposure Y (45+N*51) ∧ View H.main Y ∧
      get Y .gram 13 0 5=m ∧ Present Y N A₀.shelf.axes:=by
  let G:=WordRAM.put H.main .gram 13 0 5 m
  have a:=cfg.constants
  have t : Exec H.main H.env savedHead G 41:=.store (a.literal _ (by decide)) .zero
    (a.literal _ (by decide)) (var_read cfg.hit)
  have af : Chrono.Frame H.main G 13 0:=Chrono.Frame.id.put _ _
  have rows : tracks G 0 N (number A₀):=fun i hi=>
    (af.gr 8 (a.space.down (by decide)) 0 small_zero (by decide) _).trans (r i hi)
  obtain ⟨y,e,w,v⟩:=visible a len rows
  have sm:=a.space
  rw [show 45+N*51=41+(4+N*51) by omega]
  refine ⟨y,.both t e,⟨?_,?_,?_,fun _ n=>(w.other _ n).trans (af.other _ n)⟩,?_,v⟩
  · intro p sp _ np nr i j
    have t : Small b (idx b i).val:=(idx b i).isLt
    have eq : idx b (idx b i).val=idx b i:=Fin.ext (idx_eq t)
    simpa only [get,eq] using (w.gr p sp _ t (.inl nr) j).trans (af.gr _ sp _ t (.inl np) j)
  · intro k l i
    have t : Small b (idx b i).val:=(idx b i).isLt
    have eq : idx b (idx b i).val=idx b i:=Fin.ext (idx_eq t)
    have sk : Small b k:=sm.down (by omega)
    have ne : (idx b k).val ≠ 5:=by rw [idx_eq sk];omega
    have pre : get G .gram 13 i k=get H.main .gram 13 i k:=by
      simp only [G,get,WordRAM.put,ne,and_false,ite_false]
    rw [←pre]
    simpa only [get,eq] using w.gr 13 (sm.down (by decide)) _ t (by omega) k
  · intro j l ne k
    have sj:=sm.down (show j≤66 by omega)
    exact (w.gr 8 (sm.down (by decide)) _ sj (.inr ne) k).trans
      (af.gr 8 (sm.down (by decide)) _ sj (.inl (by decide)) k)
  rw [w.gr 13 (sm.down (by decide)) _ small_zero (by decide)]
  unfold G
  rw [read_put _ _ _ (sm.down (by decide)) small_zero (sm.down (by decide)) _ _ _ cfg.hit.fit]
  rfl

#print axioms expose

end Grow
end Flow
end WordRAM.Native.Consult.Track

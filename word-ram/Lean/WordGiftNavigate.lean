import WordGiftExecute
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

def trial (i jump : Nat) := Code.branch .zero (.add (.reg .old) (lit (-(i:Int)))) jump

theorem compareAt (site : prog.getD p (.ordinary .abort)=trial i q) (ok : Small b p)
    (sm : i≤4) (h : atReg H.env .old n) (co : Const H.env) :
    Tick C I prog (atPC σ H p) (.step (atPC σ H (if n≤i then q else p+1))) (8+2*i):=by
  have z : Tick C I prog (atPC σ H p) (chosen (Ordinary.go σ p) H 0 (↑n+(-↑i)) q)
      (1+(1+(1+2*(-(↑i:Int)).natAbs)+1)+4):=by
    unfold Tick Native.fetch atPC
    change Do C I (Ordinary.go σ p) H (prog.getD (idx b p).val _) _ _
    rw [idx_eq ok,site]
    exact Do.branch (c:=1) (v:=1+(1+2*(-(↑i:Int)).natAbs)+1) .zero (.add (var_read h) (co.literal _ (by omega)) (by
      unfold Fits; have e:=co.space;unfold atReg at h;have w:=(H.env .old).property;unfold Fits at w;rw [h] at w;unfold Small at e; omega))
  have e : chosen (Ordinary.go σ p) H 0 (↑n+(-↑i)) q=.step (atPC σ H (if n≤i then q else p+1)):=by
    unfold chosen atPC Ordinary.go Ordinary.next
    rw [idx_eq ok]
    by_cases l : n≤i
    · rw [ite_eq_left l,ite_eq_left (by omega)]
    rw [ite_eq_right l,ite_eq_right (by omega)]
    rfl
  rw [e,show 1+(1+(1+2*(-(↑i:Int)).natAbs)+1)+4=8+2*i by omega] at z
  exact z

def forks (p₁ p₂ p₃ p₄ alt : Nat) :=
  [trial 0 alt,trial 1 p₁,trial 2 p₂,trial 3 p₃,.ordinary (.jump p₄)]

def land (p₁ p₂ p₃ p₄ alt n : Nat) :=
  if n≤0 then alt else if n≤1 then p₁ else if n≤2 then p₂ else if n≤3 then p₃ else p₄

variable {p₂ p₃ p₄ alt : Nat}

theorem splitAt (site : Lines b p (forks p₁ p₂ p₃ p₄ alt) prog)
    (h : atReg H.env .old n) (co : Const H.env) :
    ∃t,Run C I prog (atPC σ H p) (.step (atPC σ H (land p₁ p₂ p₃ p₄ alt n))) t ∧ t≤45:=by
  have cap : Small b (p+5):=site.cap
  have b₁:=compareAt (C:=C) (I:=I) (σ:=σ) (q:=alt) (i:=0) (p:=p)
    (site.line 0 (by change 0<5;decide)) (cap.down (by omega)) (by decide) h co
  have b₂:=compareAt (C:=C) (I:=I) (σ:=σ) (q:=p₁) (i:=1) (p:=p+1)
    (site.line 1 (by change 1<5;decide)) (cap.down (by omega)) (by decide) h co
  have b₃:=compareAt (C:=C) (I:=I) (σ:=σ) (q:=p₂) (i:=2) (p:=p+2)
    (site.line 2 (by change 2<5;decide)) (cap.down (by omega)) (by decide) h co
  have b₄:=compareAt (C:=C) (I:=I) (σ:=σ) (q:=p₃) (i:=3) (p:=p+3)
    (site.line 3 (by change 3<5;decide)) (cap.down (by omega)) (by decide) h co
  have endAt:=jumpAt (C:=C) (I:=I) (σ:=σ) (H:=H) (pc:=p+4) (dest:=p₄)
    (cap.down (by omega)) (site.line 4 (by change 4<5;decide))
  unfold land
  by_cases e₁ : n≤0
  · rw [ite_eq_left e₁] at b₁ ⊢;exact ⟨_,.one b₁,by decide⟩
  rw [ite_eq_right e₁] at b₁ ⊢
  by_cases e₂ : n≤1
  · rw [ite_eq_left e₂] at b₂ ⊢;exact ⟨_,.more b₁ (.one b₂),by decide⟩
  rw [ite_eq_right e₂] at b₂ ⊢
  by_cases e₃ : n≤2
  · rw [ite_eq_left e₃] at b₃ ⊢;exact ⟨_,.more b₁ (.more b₂ (.one b₃)),by decide⟩
  rw [ite_eq_right e₃] at b₃ ⊢
  by_cases e₄ : n≤3
  · rw [ite_eq_left e₄] at b₄ ⊢;exact ⟨_,.more b₁ (.more b₂ (.more b₃ (.one b₄))),by decide⟩
  rw [ite_eq_right e₄] at b₄ ⊢
  exact ⟨_,.more b₁ (.more b₂ (.more b₃ (.more b₄ (.one endAt)))),by decide⟩


def left (swing : Bool) := packet .inner .blk .tj swing
def right (swing : Bool) := packet .outer .hit .ti swing

def gap (T : TensorBlocks.Table) := WordAudit.Foreign.Weave.width (installRig (header T))+17

theorem laneLength : (lane a front ex exit p e).length=gap a.tab:=by
  unfold lane engrave gap
  rw [List.length_append, WordAudit.Foreign.Weave.span];rfl

def block (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (ex : Exits) (exit p alt : Nat) :=
  let v₁:=p+5
  let v₂:=v₁+gap a.tab
  let v₃:=v₂+gap a.tab
  let v₄:=v₃+gap a.tab
  forks v₁ v₂ v₃ v₄ alt ++
  (lane a front ex exit v₁ (left true) ++
  (lane a front ex exit v₂ (left false) ++
  (lane a front ex exit v₃ (right true) ++ lane a front ex exit v₄ (right false))))

theorem lengthBlock : (block a front ex exit p alt).length=5+4*gap a.tab:=by
  simp only [block,List.length_append,laneLength,show ∀u v w x y,(forks u v w x y).length=5 from
    fun _ _ _ _ _=>rfl];omega

def Chosen (a : Recipe .rect (2*k) (4*k+1)) (front prog : List Code) (ex : Exits) (exit alt d b t : Nat) :=
  match d with
  | 1 => Lines b t (lane a front ex exit t (left true)) prog
  | 2 => Lines b t (lane a front ex exit t (left false)) prog
  | 3 => Lines b t (lane a front ex exit t (right true)) prog
  | 4 => Lines b t (lane a front ex exit t (right false)) prog
  | _ => t=alt

theorem choose (loc : Lines b p (block a front ex exit p alt) prog)
    (h : atReg H.env .old d) (sz : d≤4) (co : Const H.env) :
    ∃u t,Run C I prog (atPC σ H p) (.step (atPC σ H u)) t ∧ t≤45 ∧
      Chosen a front prog ex exit alt d b u:=by
  unfold block at loc
  obtain ⟨start,g⟩:=Sweep.split loc
  change Lines b (p+5) _ prog at g
  obtain ⟨l₁,g⟩:=Sweep.split g
  rw [laneLength] at g
  obtain ⟨l₂,g⟩:=Sweep.split g
  rw [laneLength] at g
  obtain ⟨l₃,l₄⟩:=Sweep.split g
  rw [laneLength] at l₄
  obtain ⟨t,go,fee⟩:=splitAt (C:=C) (I:=I) (σ:=σ) start h co
  refine ⟨_,t,go,fee,?_⟩
  rcases show d=0∨d=1∨d=2∨d=3∨d=4 by omega with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact l₁
  · exact l₂
  · exact l₃
  · exact l₄

theorem acting (act : arc src i j=response rev l c) :
    src.joining i j=direct src l c rev:=by
  rw [←Frontline.sameFuse]
  simp only [Frontline.fuseAt]
  unfold arc at act;rw [act]
  cases rev <;> rfl

#print axioms splitAt
#print axioms choose
#print axioms acting
end Flow
end WordRAM.Native.Consult.Track

import WordGiftForfeit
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

variable {c₀ : Bool}

def rate (a : Recipe .rect (2*k) (4*k+1)) (E : Expr) (m t : Nat):=
  1+(Tint.load E+14)*physical m+rankBill a m t

theorem one (sc : Scalars P) (C : Codec F f) (weights : Ix b→Word b)
    (ask : Ask H E d) (fixed : Const H.env) (lt : d<physical inp.n)
    (st : Start prog inp (pack x X pc) n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (tick₀ : tick (width inp.n) S (StencilDetach.op F d c₀)=some (U,j))
    (loc : Lines b pc (seek pc 20 E) prog)
    (site : Site prog (StencilEdit.cmd a (.retire c₀)) (pc+5) ret)
    (target : ret≤n) (high : pc+5≤n)
    (space : Small b (n+rate a E inp.n j)) :
    ∃Z G t,Run C (env C inp weights) prog (state C H (pack x X pc))
      (.step (state C G (pack x Z ret))) t ∧
      t≤rate a E inp.n j ∧ Hold H G ∧ Start prog inp (pack x Z ret) (n+t) ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧ Frame a.tab (physical inp.n) D X Z:=by
  have sn:=space.down (Nat.le_add_right n _)
  have snn : physical inp.n≤n:=buf.live.factors.dim ▸ st.moves.2 1
  let σ:=lower b C (pack x X pc)
  obtain ⟨τ,J,t,r,le,h,u⟩:=issue (C:=C) (I:=env C inp weights) (σ:=σ)
    loc ask fixed ⟨rfl,rfl,fun _ _=>rfl⟩ (fixed.space.down (by decide)) (sn.down (by omega))
  have start : atPC σ H pc=state C H (pack x X pc):=rfl
  rw [start] at r
  let υ:=Ordinary.go τ (pc+5)
  have eq (i : Nat) (si : Small b i) : index σ i=X.ix i:=by
    change (idx b (X.ix (idx b i).val)).val=X.ix i
    rw [idx_eq si];exact idx_eq (sn.down (st.moves.2 i))
  have view : Display C x X υ n:=by
    refine ⟨fun i si fix=>(u.same i si (by unfold StencilQuiet.Fixed at fix;omega)).trans (eq i si),
      u.data,u.out,?_⟩
    intro i hi
    change index τ i≤n
    by_cases p:i=20
    · subst i;rw [u.val];omega
    have si:=fixed.space.down (show i≤_ by omega)
    rw [u.same i si p,eq i si];exact st.moves.2 _
  obtain ⟨y,a₀,b₀,f₀⟩:=reloaded view (fixed.space.down (by decide))
    (idx_eq (sn.down high)) (Track.startAt st (Nat.le_refl _) high) buf
  let Y:=reload X υ
  have lit : state C J (pack x Y (pc+5))=atPC τ J (pc+5):=by
    unfold state;rw [show lower b C (pack x Y (pc+5))=υ from y];rfl
  let op:=StencilDetach.op F d c₀
  have b₁ : Loaded Y (physical inp.n) (width inp.n) D op:=.change (.retire c₀ u.val lt)
  obtain ⟨Z,m,price,path,table,frame⟩:=loaded b₀ b₁ tick₀
  have bill₀ : quoteEdit a (physical inp.n) (width inp.n) op j=rankBill a inp.n j:=by
    cases c₀ <;> change 1*_+0*_+_=_
    all_goals rw [Nat.one_mul,Nat.zero_mul,Nat.add_zero];rfl
  rw [bill₀] at price
  have runOn (site : Site prog (edit a op) (pc+5) ret) :
      ∃z,z≤m ∧ Start prog inp (pack x Z ret) (n+z) ∧
        Run C (env C inp weights) prog (state C J (pack x Y (pc+5)))
          (.step (state C J (pack x Z ret))) (z+1):=by
    obtain ⟨front,back,pr,pc'⟩:=site
    rw [pr,pc'] at a₀ ⊢
    obtain ⟨z,zl,zs,zw⟩:=FieldCPU.run sc C J weights front back ret path a₀
      (space.down (by unfold rate;omega))
    exact ⟨z,zl,Track.startAt zs (Nat.le_refl _) (by omega),zw⟩
  obtain ⟨z,zl,zs,zw⟩:=runOn (by cases c₀ <;> exact site)
  rw [lit] at zw
  refine ⟨Z,J,_,r.append zw,?_,h,Track.startAt zs (by omega) (by omega),table,f₀.trans frame⟩
  have up:=Nat.mul_le_mul_left (Tint.load E+14) (show d+1≤physical inp.n from lt)
  unfold rate;omega

#print axioms one

end Fuse
end Flow
end WordRAM.Native.Consult.Track


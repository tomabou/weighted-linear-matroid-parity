import WordGiftOne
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

variable {ops : List (Op F)} {op : Op F}
def donor := fetch8 13 (.reg .inner)
def tariffs (a : Recipe .rect (2*k) (4*k+1)) (m r t : Nat) :=
  r * (1+(Tint.load donor+14)*physical m+(StencilEdit.factor a.tab*(physical m*width m)+1))+
  t*(StencilRepeat.fee a (physical m)+256*(physical m)^2)

theorem combine (a : Recipe .rect (2*k) (4*k+1)) (m i j r t : Nat):
    rate a donor m i + (rate a donor m j + tariffs a m r t)=tariffs a m (2+r) (i+(j+t)):=by
  unfold rate rankBill tariffs
  simp only [Nat.add_mul,Nat.two_mul]
  omega

theorem splitRun (r : FiveStoreBudget.run w S (op::ops)=some (U,j)) :
    ∃T i l, tick w S op=some (T,i) ∧ FiveStoreBudget.run w T ops=some (U,l) ∧ j=i+l:=by
  rw [FiveStoreBudget.run] at r
  cases e:tick w S op with
  | none=>rw [e] at r;contradiction
  | some p=>
    rw [e,Option.bind_some] at r
    cases g:FiveStoreBudget.run w p.1 ops with
    | none=>rw [g] at r;contradiction
    | some q=>
      rw [g,Option.map_some,Option.some.injEq,Prod.mk.injEq] at r
      exact ⟨_,_,_,rfl,by rw [←r.1];exact g,r.2.symm⟩

structure DoubleSite (a : Recipe .rect (2*k) (4*k+1)) (b : Nat) (prog : List Code)
    (p q ret : Nat) : Prop where
  row : Lines b p (seek p 20 donor) prog
  left : Site prog (StencilEdit.cmd a (.retire false)) (p+5) q
  col : Lines b q (seek q 20 donor) prog
  right : Site prog (StencilEdit.cmd a (.retire true)) (q+5) ret

theorem both (sc : Scalars P) (C : Codec F f) (weights : Ix b→Word b)
    (ask : get H.main .gram 8 13 i=d) (idx₀ : atReg H.env .inner i)
    (fixed : Const H.env) (lt : d<physical inp.n)
    (st : Start prog inp (pack x X p) n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (paid : FiveStoreBudget.run (width inp.n) S (.retireRow d::.retireCol d::ops)=some (U,j))
    (loc : DoubleSite a b prog p q ret)
    (target : ret≤n) (hp : p+5≤n) (hq : q+5≤n)
    (space : Small b (n+tariffs a inp.n (2+r) j)) :
    ∃Z G t T e l,Run C (env C inp weights) prog (state C H (pack x X p))
      (.step (state C G (pack x Z ret))) t ∧
      t+tariffs a inp.n r l≤tariffs a inp.n (2+r) j ∧ Hold H G ∧
      Start prog inp (pack x Z ret) (n+t) ∧
      Buffer a.tab T (physical inp.n) (width inp.n) D Z ∧ Frame a.tab (physical inp.n) D X Z ∧
      FiveStoreBudget.run (width inp.n) T ops=some (U,l) ∧ j=e+l:=by
  obtain ⟨T,i₁,g,y,z,rfl⟩:=splitRun paid
  obtain ⟨T',i₂,l,y',z',rfl⟩:=splitRun z
  rw [←combine] at space ⊢
  have a' : Ask H donor d:=fetchKey fixed (askReg idx₀ (by decide)) (by decide) ask
  obtain ⟨Z,G,t,p₀,t₀,h₀,u,v,f₀⟩:=one (c₀:=false) sc C weights a' fixed lt st buf y
    loc.row loc.left (by omega) hp (space.down (by omega))
  have a'' : Ask G donor d:=fun _ w=>a' _ (h₀.trans w)
  obtain ⟨Z',G',t',p₁,t₁,h₁,u',v',f₁⟩:=one (c₀:=true) sc C weights a'' (h₀.keep fixed) lt u v y'
    loc.col loc.right (by omega) (by omega) (space.down (by omega))
  exact ⟨Z',G',t+t',T',i₁+i₂,l,p₀.append p₁,by omega,h₀.trans h₁,
    Track.startAt u' (by omega) (by omega),v',f₀.trans f₁,z',by omega⟩

#print axioms both

end Fuse
end Flow
end WordRAM.Native.Consult.Track


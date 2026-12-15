import WordGiftFeed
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

def enter (p : Nat) (e : Feed) (yes no : Nat) :=
  seek p 22 e.row ++ seek (p+5) 23 e.col ++ seek (p+10) 15 e.item ++
  [.branch e.direction .zero yes,.ordinary (.jump no)]

def tariff (e : Feed) (N : Nat) :=
  (Tint.load e.row + Tint.load e.col + Tint.load e.item + Tint.load e.direction + 51)*(N+1)

structure Ports (σ τ : State b f) (r c l : Nat) : Prop where
  row : index τ 22=r
  col : index τ 23=c
  target : index τ 15=l
  data : τ.data=σ.data
  out : τ.out=σ.out
  fixed : ∀k,Small b k→k≠22→k≠23→k≠15→index τ k=index σ k

theorem face (site : Lines b p [.branch E .zero a₀,.ordinary (.jump a₁)] prog)
    (read : Ask H E (if rev then 0 else 1)) (h : Hold H G) :
    ∃t,Run C I prog (atPC σ G p) (.step (atPC σ G (if rev then a₀ else a₁))) t ∧
      t≤Tint.load E+6:=by
  have cap : Small b (p+2):=site.cap
  have ok:=cap.down (show p≤p+2 by omega)
  obtain ⟨k,r,w⟩:=read G h
  have v : Tick C I prog (atPC σ G p)
      (chosen (Ordinary.go σ p) G ↑(if rev then 0 else 1:Nat) 0 a₀) (k+1+4):=by
    unfold Tick Native.fetch atPC
    change Do C I (Ordinary.go σ p) G (prog.getD (idx b p).val _) _ _
    have loc : prog.getD p (.ordinary .abort)=.branch E .zero a₀:=site.line 0 (by change 0<2;decide)
    rw [idx_eq ok,loc]
    exact Do.branch (c:=k) (v:=1) r .zero
  cases rev
  · have h : chosen (Ordinary.go σ p) G ↑(if false then 0 else 1:Nat) 0 a₀ =
        .step (atPC σ G (p+1)):=by simp [chosen,atPC,Ordinary.go,Ordinary.next,idx_eq ok]
    rw [h] at v
    have e:=jumpAt (C:=C) (I:=I) (σ:=σ) (H:=G) (dest:=a₁)
      (cap.down (show p+1≤p+2 by omega)) (site.line 1 (by change 1<2;decide))
    exact ⟨_,.more v (.one e),by omega⟩
  have h : chosen (Ordinary.go σ p) G ↑(if true then 0 else 1:Nat) 0 a₀ =
      .step (atPC σ G a₀):=by simp [chosen,atPC,Ordinary.go]
  rw [h] at v;exact ⟨_,.one v,by omega⟩

theorem send (site : Lines b p (enter p e a₀ a₁) prog)
    (fixed : Const H.env) (read : Values H r c l rev e)
    (room : Small b N) (sr : r<N) (sc : c<N) (sl : l<N) :
    ∃τ J t, Run C I prog (atPC σ H p) (.step (atPC τ J (if rev then a₀ else a₁))) t ∧
      t≤tariff e N ∧ Hold H J ∧ Ports σ τ r c l:=by
  obtain ⟨s₀,s₁⟩:=Sweep.split site
  obtain ⟨s₂,s₃⟩:=Sweep.split s₀
  obtain ⟨s₄,s₅⟩:=Sweep.split s₂
  have q : Hold H H:=⟨rfl,rfl,fun _ _=>rfl⟩
  have cap:=fixed.space
  obtain ⟨τ,J,t,z,x,w,k⟩:=issue (I:=I) (C:=C) (σ:=σ)
    s₄ read.row fixed q (cap.down (by decide)) (room.down (by omega))
  obtain ⟨υ,G,t',y,b₀,a,v⟩:=issue (I:=I) (C:=C) (σ:=τ)
    s₅ read.col fixed w (cap.down (by decide)) (room.down (by omega))
  obtain ⟨η,Y,j,b₁,c₀,d,m⟩:=issue (I:=I) (C:=C) (σ:=υ)
    s₃ read.item fixed a (cap.down (by decide)) (room.down (by omega))
  obtain ⟨i,y₀,c₁⟩:=face (I:=I) (C:=C) (σ:=η) s₁ read.direction d
  refine ⟨η,Y,_,z.append (y.append (b₁.append y₀)),?_,d,
    (m.same 22 (cap.down (by decide)) (by decide)).trans
      ((v.same 22 (cap.down (by decide)) (by decide)).trans k.val),
    (m.same 23 (cap.down (by decide)) (by decide)).trans v.val,m.val,
    m.data.trans (v.data.trans k.data),m.out.trans (v.out.trans k.out),
    fun j small j₁ j₂ j₃=>(m.same j small j₃).trans ((v.same j small j₂).trans (k.same j small j₁))⟩
  have h₁:=Nat.mul_le_mul_left (Tint.load e.row+14) (show r+1≤N+1 by omega)
  have h₂:=Nat.mul_le_mul_left (Tint.load e.col+14) (show c+1≤N+1 by omega)
  have h₃:=Nat.mul_le_mul_left (Tint.load e.item+14) (show l+1≤N+1 by omega)
  have h₄:=Nat.mul_le_mul_left (Tint.load e.direction+9) (show 1≤N+1 by omega)
  unfold tariff
  simp only [Nat.add_mul,Nat.mul_one] at h₁ h₂ h₃ h₄ x b₀ c₀ ⊢
  omega

#print axioms send
end Flow
end WordRAM.Native.Consult.Track

import WordGiftWired
namespace WordAudit.Foreign.Weave
open WordRAM WordRAM.Native WordRAM.Ordinary
open Merge (Loaded)
open Agenda (agenda job seed)
open Bisect (tree)
open Probe (index set set_index setpc nextpc set_ok Lines)
open ParityCode Lean.Grind
set_option maxHeartbeats 1900000
set_option maxRecDepth 5700
variable {b f g a c e n h d p q t k i j m r u v w z X Y Z:Nat}
variable {xs ys zs:List Nat}

variable {s t' u':Slots} {c' d':Plot} {o:Atom} {pc:Nat}

variable {y:Slots} {l:Nat}

variable {D A T P Q:Nat}

variable {N:Nat}

open FiveIndexCost (depth)

def lanes (h:Nat) := copy 7 9 ⋈ₛ shiftBy h 10 10 ⋈ₛ shiftBy h 11 11 ⋈ₛ
  shiftBy h 16 12 ⋈ₛ copy 9 7

def lanePrice (N:Nat) := 132*N+74

theorem arrange (lo:26<h) (start:s (h+5)+N=D) (size:s h=N) :
    ∃v,Paint (lanes h) s v (lanePrice N) ∧
      v 10=D+9*N ∧ v 11=D+10*N ∧ v 16=D+11*N ∧ v 7=s 9 ∧
      ∀i,i≠7→i≠10→i≠11→i≠16→v i=s i:=by
  let x:=write s 7 (s 9)
  have push:Paint (copy 7 9) s x 1:=.act _ _
  have cap:x (h+5)+N=D:=by simp [x,write,show h+5≠7 by omega,start]
  have width:x h=N:=by simp [x,write,show h≠7 by omega,size]
  obtain ⟨t,a,u,keep⟩:=arrow lo (i:=10) (by decide) (by decide) cap width 10
  obtain ⟨r,b,v,safe⟩:=arrow lo (i:=11) (by decide) (by decide)
    (s:=t) (D:=D) (N:=N) (by rw [keep _ (by omega) (by omega),cap]) (by rw [keep _ (by omega) (by omega),width]) 11
  obtain ⟨w,c,z,last⟩:=arrow lo (i:=16) (by decide) (by decide)
    (s:=r) (D:=D) (N:=N) (by rw [safe _ (by omega) (by omega),keep _ (by omega) (by omega),cap])
    (by rw [safe _ (by omega) (by omega),keep _ (by omega) (by omega),width]) 12
  let y:=write w 9 (w 7)
  have pop:Paint (copy 9 7) w y 1:=.act _ _
  refine ⟨y,(push.join (a.join (b.join (c.join pop)))).le (by unfold lanePrice;omega),?_,?_,?_,?_,?_⟩
  · change w 10=_
    rw [last 10 (by decide) (by decide),safe 10 (by decide) (by decide)]
    omega
  · change w 11=_
    rw [last 11 (by decide) (by decide)]
    omega
  · change w 16=_;omega
  · change w 7=_
    rw [last _ (by decide) (by decide),safe _ (by decide) (by decide),keep _ (by decide) (by decide)]
    rfl
  intro i a b c d
  by_cases eq:i=9
  · subst i
    change w 7=_
    rw [last _ (by decide) (by decide),safe _ (by decide) (by decide),keep _ (by decide) (by decide)]
    rfl
  simp [y,write,eq,last i d eq,safe i c eq,keep i b eq,x,a]

theorem lanes_peak (lo:26<h) : peak (lanes h)≤h+5:=by
  have shift (i:Nat) (hi:i≤26) (k:Nat) : peak (shiftBy h i k)≤h+5:=by
    have upper:=times_peak (i:=i) (by omega) lo k
    simp [shiftBy,copy,peak,limit,bound,upper];omega
  have a:=shift 10 (by decide) 10
  have b:=shift 11 (by decide) 11
  have c:=shift 16 (by decide) 12
  simp [lanes,copy,peak,limit,bound,a,b,c];omega



def installRig (h : Nat) :=
  lanes h ⋈ₛ copy 27 10 ⋈ₛ copy 30 11 ⋈ₛ clear 28 ⋈ₛ clear 29 ⋈ₛ copy 14 1

def chargeRig (N : Nat) := lanePrice N + 5

def aside (i : Nat) :=
  i≠7 ∧ i≠10 ∧ i≠11 ∧ i≠14 ∧ i≠16 ∧ (i<27 ∨ 30<i)

structure Mounted (s v : Slots) (D N : Nat) : Prop where
  first : v 27=D+9*N
  last : v 30=D+10*N
  row : v 16=D+11*N
  cap : v 14=N
  tip : v 28=0
  bud : v 29=0
  t₀ : v 10=D+9*N
  t₁ : v 11=D+10*N
  t₂ : v 7=s 9
  same : ∀i,aside i→v i=s i

theorem installRig_peak (lo : 30<h) : peak (installRig h)≤h+5:=by
  have u:=lanes_peak (h:=h) (by omega)
  simp only [installRig,copy,clear,peak,limit,bound];omega

theorem rigRun (lo:30<h) (start:s (h+5)+N=D) (size:s h=N) (one:s 1=N) :
    ∃v,Paint (installRig h) s v (chargeRig N) ∧ Mounted s v D N:=by
  obtain ⟨t,a,l,r,z,tmp,keep⟩:=arrange (h:=h) (by omega) start size
  let w:=write t 27 (t 10)
  let u:=write w 30 (w 11)
  let j:=write u 28 0
  let y:=write j 29 0
  let v:=write y 14 (y 1)
  have a₁ : Paint (copy 27 10) t w 1:=.act _ _
  have a₂ : Paint (copy 30 11) w u 1:=.act _ _
  have a₃ : Paint (clear 28) u j 1:=.act _ _
  have a₄ : Paint (clear 29) j y 1:=.act _ _
  have a₅ : Paint (copy 14 1) y v 1:=.act _ _
  refine ⟨v,a.join (a₁.join (a₂.join (a₃.join (a₄.join a₅)))),l,r,z,?_,rfl,rfl,l,r,tmp,?_⟩
  · exact (keep 1 (by decide) (by decide) (by decide) (by decide)).trans one
  intro i hi
  unfold aside at hi
  have e:=keep i (by omega) (by omega) (by omega) (by omega)
  simp [v,y,j,u,w,write,show i≠14 by omega,show i≠29 by omega,show i≠28 by omega,
    show i≠30 by omega,show i≠27 by omega,e]

#print axioms rigRun
end WordAudit.Foreign.Weave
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

namespace Bridge
open WordAudit.Foreign.Weave (emit installRig chargeRig Mounted Capped aside)
open Arena (pinned liftTape)
theorem mounted (d : Display C x X σ n)
    (buf : Buffer T S N w D X) (high : D+16*N≤X.ix (header T+1))
    (a : Start prog inp (pack x X pc) n) (head : Small b (header T+5))
    (site : Lines b p (emit (installRig (header T)) p) prog) (pos : σ.pc.val=p)
    (room : Small b (n+chargeRig N)) :
    ∃τ t,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) t ∧ t≤chargeRig N ∧
      τ.pc.val=p+WordAudit.Foreign.Weave.width (installRig (header T)) ∧
      (∃y,Mounted (index σ) y D N ∧ ∀i,Small b i→index τ i=y i) ∧ Shown C x T N D X τ n ∧
      ∀i,Small b i→31≤i→index τ i=X.ix i:=by
  have low : 30<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have cap : Capped (index σ) n:=by
    intro i
    by_cases h:i<27
    · exact d.low i h
    have e : index σ i=index σ (idx b i).val:=by
      rw [index,index,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)]
    rw [e]
    by_cases v:(idx b i).val<27
    · exact d.low _ v
    rw [d.fixed _ (idx b i).isLt (.inr (.inr (by omega)))]
    exact a.moves.2 _
  have size : index σ (header T)=N:=
    (d.fixed _ (head.down (by omega)) (.inr (.inr (by omega)))).trans buf.live.dim
  have base : index σ (header T+5)+N=D:=by
    rw [d.fixed _ head (.inr (.inr (by omega)))];exact buf.ptr.symm
  have one : index σ 1=N:=(d.fixed _ (head.down (by omega)) (.inl (by decide))).trans buf.live.factors.dim
  obtain ⟨y,u,k₀⟩:=WordAudit.Foreign.Weave.rigRun low base size one
  obtain ⟨τ,t,r,pay,after,eq,dat,out⟩:=WordAudit.Foreign.Weave.realize
    (C:=C) (I:=I) (H:=H) u site (head.down (WordAudit.Foreign.Weave.installRig_peak low)) pos cap room
  have fixed (i : Nat) (si : Small b i) (z : aside i) :=
    (eq i si).trans (k₀.same i z)
  have hi : D+16*N≤n:=high.trans (a.moves.2 _)
  have left (i : Nat) (si : Small b i) (li : 31≤i) : index τ i=X.ix i:=
    (fixed i si (by unfold aside;omega)).trans (d.fixed i si (.inr (.inr (by omega))))
  refine ⟨τ,t,r,pay,after,⟨y,k₀,eq⟩,⟨?_,dat.trans d.data,out.trans d.out,?_⟩,left⟩
  · intro i si v;unfold pinned at v
    have l:=buf.live.rptr
    have e:=buf.ptr
    exact (fixed i si (by unfold aside;omega)).trans (d.fixed i si (by unfold StencilQuiet.Fixed;omega))
  intro i si
  rw [eq i si]
  by_cases q : aside i
  · rw [k₀.same i q];exact cap _
  unfold aside at q
  have e : i=7∨i=10∨i=11∨i=14∨i=16∨i=27∨i=28∨i=29∨i=30:=by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [k₀.first,k₀.last,k₀.row,k₀.cap,k₀.tip,k₀.bud,k₀.t₀,k₀.t₁,k₀.t₂] <;>
    first | exact cap _ | omega

#print axioms mounted
end Bridge
end WordRAM.Native.Consult.Track

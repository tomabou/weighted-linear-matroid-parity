import WordReleaseWire
import WordBootWordLength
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
open FieldCPU.Seal (kept)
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

namespace Wire
open Stage.Layout (Region placedLength)
open WordAudit.Schur.Scratch (slot Saved Alias)
open WordField.Gate (blockCmd)
open WordRAM.Native.Consult.Track.Flow (seek)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200
variable {r₁ c₁ pre₁ e₁ l₁:Nat}
variable {high₀:Nat} {job:Job}

def rankFee (a:Recipe .rect (2*k) (4*k+1)) (m t:Nat):=maskCharge m+prep a m+rankBill a m t

theorem rank (sc:Scalars P) (C:Codec F f) (H:File b) (weights:Ix b→Word b)
    (site:Region prog pc (armAt a job pc ret)) (endAt:ret≤n) (fits:prog.length≤n)
    (sp:src.desk.shelf.Sparse) (model:Model src name top S)
    (ag:Agree src dst name Ω top high₀) (sm:high₀≤physical inp.n)
    (ok:Safe src dst J₀') (fit:WordField.Painter.Fits dst Ω (physical inp.n) J₀' job limit l)
    (buf:Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (dir:Directory b n D (physical inp.n) X dst Ω)
    (rig:Rig X a.tab (physical inp.n) D limit l Ω J₀')
    (row:X.ix 22=name J₀'.row) (col:X.ix 23=name J₀'.col)
    (st:Start prog inp (pack x X pc) n)
    (outcome:tick (width inp.n) S (J₀'.op src dst Ω)=some (U,i))
    (room:Small b (n+rankFee a inp.n i)):
    ∃Z t,Run C (env C inp weights) prog (state C H (pack x X pc))
      (.step (state C H (pack x Z ret))) t ∧ t≤rankFee a inp.n i ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧ Start prog inp (pack x Z ret) (n+t) ∧
      X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      ∀j,D+11*physical inp.n≤j→j<X.ix (header a.tab+1)→Z.ix j=X.ix j:=by
  obtain ⟨q,r,e,f,g,h,l⟩:=armSite site fits
  unfold arrive at f
  rw [←fit.rev,←fit.signed] at f
  have editAt:Site prog (edit a (J₀'.op src dst Ω)) r ret:=g
  have charge:=Flow.bill a inp.n i J₀' src dst Ω
  obtain ⟨Z,t,path,fee,fr⟩:=Portal.Track.commit sc C H weights e f editAt sp model ag ok fit dir rig buf sm
    row col st h l outcome endAt (by rw [charge];unfold rankFee at room;exact room.down (by omega))
  rw [charge] at fee
  exact ⟨Z,t,path,fee,fr⟩

def pairFee (a:Recipe .rect (2*k) (4*k+1)) (m t:Nat):=
  rate a (physicalAt 7) m 0+rate a (physicalAt 7) m t

theorem rimPair (sc:Scalars P) (C:Codec F f) (weights:Ix b→Word b)
    (ask:Ask H (physicalAt 7) d) (fixed:Const H.env) (lt:d<physical inp.n)
    (st:Start prog inp (pack x X p) n)
    (buf:Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (paid:FiveStoreBudget.run (width inp.n) S [.retireRow d,.retireCol d]=some (U,j))
    (pos:Region prog p (rimAt a false p q)) (loc:Region prog q (rimAt a true q ret))
    (target:ret≤n) (fits:prog.length≤n) (space:Small b (n+pairFee a inp.n j)):
    ∃Z G t,Run C (env C inp weights) prog (state C H (pack x X p))
      (.step (state C G (pack x Z ret))) t ∧
      t≤pairFee a inp.n j ∧ Hold H G ∧ Start prog inp (pack x Z ret) (n+t) ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧ Frame a.tab (physical inp.n) D X Z:=by
  obtain ⟨T,i₁,g,y,z,rfl⟩:=splitRun paid
  obtain ⟨T',i₂,l,y',z',rfl⟩:=splitRun z
  simp only [FiveStoreBudget.run,Option.some.injEq,Prod.mk.injEq] at z'
  obtain ⟨rfl,rfl⟩:=z'
  have cap:=space.down (Nat.le_add_right n _)
  have enough:=cap.down fits
  obtain ⟨fr₁,fr₂⟩:=pos.part (q:=p+5) rfl
  obtain ⟨fc₁,fc₂⟩:=loc.part (q:=q+5) rfl
  have sq:=fc₂.low fits
  have sum:pairFee a inp.n (i₁+(i₂+0))=rate a (physicalAt 7) inp.n i₁+rate a (physicalAt 7) inp.n i₂:=by
    unfold pairFee rate rankBill
    rw [Nat.zero_mul,Nat.add_zero i₂,Nat.add_mul i₁ i₂]
    omega
  rw [sum] at space ⊢
  obtain ⟨Z,G,t,p₀,t₀,h₀,u,v,f₀⟩:=one (c₀:=false) sc C weights ask fixed lt st buf y
    (fr₁.line enough) fr₂.site (by omega) (fr₂.low fits) (space.down (by omega))
  have again:Ask G (physicalAt 7) d:=fun _ w=>ask _ (h₀.trans w)
  obtain ⟨Z',G',t',p₁,t₁,h₁,u',v',f₁⟩:=one (c₀:=true) sc C weights again (h₀.keep fixed) lt u v y'
    (fc₁.line enough) fc₂.site (by omega) (by omega) (space.down (by omega))
  exact ⟨Z',G',t+t',p₀.append p₁,by omega,h₀.trans h₁,Track.startAt u' (by omega) (by omega),v',f₀.trans f₁⟩

#print axioms rank
#print axioms rimPair
open _root_.WordRAM.Native.Consult.Track.Flow.Fuse.Stage (unitPrice commonPrice flushPrice flatPrice guardPrice unitCap flushUnit fees flushEnough bankLinear)

def overhead (N:Nat):=
  RootBind.rate cutFeed .zero N + Bind.rate growFeed freshHigh N +
    (Tint.load hot+6) + 2*(Tint.load (physicalAt 7)+14)*N

def factor:=65*overhead 1
def budget (a:Recipe .rect (2*k) (4*k+1)) (m:Nat):=
  3*unitCap a m+factor*(m*width m*logUnit m)

def cutFee (a:Recipe .rect (2*k) (4*k+1)) (m t:Nat):=
  RootBind.rate cutFeed .zero (physical m)+rankFee a m t+pairFee a m 0

def growFee (a:Recipe .rect (2*k) (4*k+1)) (m t:Nat):=
  Tint.load hot+6+Bind.rate growFeed freshHigh (physical m)+rankFee a m t

theorem cutSplit (a:Recipe .rect (2*k) (4*k+1)) (m t r:Nat):
    cutFee a m (t+r)=RootBind.rate cutFeed .zero (physical m)+rankFee a m t+pairFee a m r:=by
  unfold cutFee pairFee rate rankFee rankBill
  rw [Nat.add_mul t r];omega

theorem linear (N:Nat):overhead N≤(N+1)*overhead 1:=by
  have a:=bankLinear (RootBind.packSlots cutFeed .zero) 1 N
  have b:=bankLinear (Bind.packSlots growFeed freshHigh) 1 N
  rw [Nat.one_mul] at a b
  unfold overhead RootBind.rate Bind.rate chargeRig WordAudit.Foreign.Weave.lanePrice
  simp only [Nat.mul_one,Nat.one_mul,Nat.mul_add,Nat.add_mul] at a b ⊢
  rw [Nat.mul_comm (2*Tint.load (physicalAt 7)) N]
  omega

theorem scaled (pos:0<m):overhead (physical m)≤factor*(m*width m*logUnit m):=by
  have w:=Nat.le_mul_of_pos_right m (FiveBound.width_pos pos)
  have l:=Nat.le_mul_of_pos_right (m*width m) (show 0<logUnit m from Nat.succ_pos _)
  have bound:physical m+1≤65*(m*width m*logUnit m):=by unfold physical;omega
  apply (linear (physical m)).trans
  unfold factor
  rw [Nat.mul_assoc,Nat.mul_comm (overhead 1),←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ bound

theorem charged (a:Recipe .rect (2*k) (4*k+1)) (m t:Nat):
    cutFee a m t≤overhead (physical m)+commonPrice a m+3*unitPrice a m+t*flushPrice a m ∧
    growFee a m t≤overhead (physical m)+commonPrice a m+3*unitPrice a m+t*flushPrice a m:=by
  unfold cutFee growFee pairFee rankFee rate rankBill overhead commonPrice unitPrice flushPrice maskCharge
  rw [Nat.zero_mul,Nat.mul_assoc 2 _ (physical m)]
  rw [Nat.mul_add (physical m+1) _ 51]
  omega

theorem amortized (a:Recipe .rect (2*k) (4*k+1)) (pos:0<m) (carry:t*width m+r≤w+3):
    cutFee a m t+r*flushUnit a m≤w*flushUnit a m+budget a m ∧
    growFee a m t+r*flushUnit a m≤w*flushUnit a m+budget a m:=by
  have q:=Nat.mul_le_mul_right (flushUnit a m) carry
  rw [Nat.add_mul,Nat.add_mul w, Nat.mul_assoc] at q
  have v:=Nat.mul_le_mul_left t (flushEnough a m pos)
  have e:=scaled pos
  obtain ⟨u,g,_⟩:=fees a pos
  unfold flatPrice at u
  unfold guardPrice at g
  obtain ⟨h,i⟩:=charged a m t
  unfold budget
  constructor <;> omega

#print axioms amortized
end Wire
end Fuse
end Flow
end WordRAM.Native.Consult.Track

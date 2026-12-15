import WordGrowAnvil
import WordGiftLung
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

namespace Stage

structure Socket (a : Recipe .rect (2*k) (4*k+1)) (b n pc ret : Nat) (prog:List Code)
    (s:Sheet F P) (i j r:Nat) (name:Nat→Nat) (top:Nat) where
  pc₁ : Nat
  pc₂ : Nat
  resume : Nat
  p : Nat
  q : Nat
  pop : Nat
  put : Site prog (WordField.Painter.cmd (Job.attach (revAt s.line r)).mode) pc pc₁
  gate : Site prog (WordField.Gate.blockCmd a.tab (entryKey s i j r).rev (entryKey s i j r).border) pc₁ pc₂
  rank : Site prog (edit a (body s i j r name top)) pc₂ resume
  loc : Dispatch a b prog resume p q pop
  hand : Site prog (StencilCode.block reload) pop ret
  low : resume+6≤n
  hp : p+5≤n
  hq : q+5≤n
  hr : pop≤n
  retAt : ret≤n
  h₁ : pc₁≤n
  h₂ : pc₂≤n

def editPrice (a : Recipe .rect (2*k) (4*k+1)) (n lost t : Nat) :=
  socketCost (physical n)+chargeAt a n lost t+2

theorem chain (C : Codec F f) (weights : Ix b→Word b)
    (en : Enabled a.tab sc inp s) (ch : Charge s i j r name top (physical inp.n) D₁ E₅)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (v : Double.Valid (physical inp.n) (event s.line i j r) en.reached.authorized.1.state.mounted.st.armed.ready.live.family)
    (d : Double.Forest H.main (physical inp.n) (event s.line i j r))
    (data : ∀y∈axes s,Decode.Data H.main s.line name y)
    (nm : Neck.Names H (physical inp.n) (event s.line i j r) i j r)
    (nums : Counter.Numbers H.main s top) (tally : get H.main .gram 5 0 9=s.book.cs.length)
    (mk : Marker.Stored H.main s.line) (model : Model s.line name top S)
    (dir : Directory b n D (physical inp.n) X s.line name)
    (st : Start prog inp (pack x X pc) n) (disp : Display C x X σ n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (head : header a.tab+5≤D) (sp : D+16*physical inp.n≤X.ix (header a.tab+1))
    (site : Carriage a.tab b n p (physical inp.n) prog) (pos : σ.pc.val=p)
    (sock : Socket a b n (site.drive.nextPC (revAt s.line r)) ret prog s i j r name top)
    (room : ∀z,z*width inp.n≤FiveStore.width S+1+reward E₅ →
      Small b (n+editPrice a inp.n (marks (physical inp.n) s.line i j).length z)) :
    ∃Z B U t cost,
      let z:=n+editPrice a inp.n (marks (physical inp.n) s.line i j).length t
      Run C (env C inp weights) prog ⟨σ,H⟩ (.step (state C B (pack x Z ret))) cost ∧
      cost≤editPrice a inp.n (marks (physical inp.n) s.line i j).length t ∧
      t*width inp.n+FiveStore.width U+reward D₁≤FiveStore.width S+1+reward E₅ ∧
      Crossed H B ∧ Start prog inp (pack x Z ret) z ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧
      Model (s.line.joining i j) (next s i j name top) (top+2) U ∧
      Directory b z D (physical inp.n) Z (s.line.joining i j) (next s i j name top) ∧
      Z.ix 19=physical inp.n ∧ X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      ∀u,D+16*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u:=by
  let N:=physical inp.n
  let lost:=(marks N s.line i j).length
  let c:=n+socketCost N
  have sz:Small b c:=(room 0 (by simp)).down (by unfold c N editPrice;omega)
  have lo:31≤header a.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  obtain ⟨Y,G,v₀,r₀,k₀,h₀,s₀,b₀,d₀,y,l,r',kept⟩:=install C weights en ch meet same arcF v d data nm nums tally
    model.toIndexed dir st disp buf head sp site pos sz
  have eq:Y.ix (header a.tab+1)=X.ix (header a.tab+1):=kept _ (by omega) (by omega)
  have hw : ∀t,t*width inp.n≤FiveStore.width S+1+2*lost → Small b (c+chargeAt a inp.n lost t) :=by
    intro t ht
    have bound:2*lost+reward D₁≤reward E₅:=(detachments ch (WordOrbit.Packed.high en.legal en.reached).2).2
    exact (room t (by omega)).down (by unfold c lost N editPrice;omega)
  have nc:n≤c:=Nat.le_add_right _ _
  obtain ⟨W,J,U,t,v₁,r₁,k₁,pay,h₁,s₁,b₁,m₁,grow,free⟩:=fromRig C weights en ch v
    (H:=G) (by rw [h₀.main];exact d) (by rw [h₀.main];exact mk)
    (h₀.const nm.const) (by rw [h₀.main];exact data) model s₀ b₀ d₀ y l r'
    sock.put sock.gate sock.rank sock.loc (sock.low.trans nc) (sock.hp.trans nc)
    (sock.hq.trans nc) (sock.hr.trans nc) (sock.h₁.trans nc) (sock.h₂.trans nc) hw
  have lt : t*width inp.n≤FiveStore.width S+1+reward E₅:=by omega
  have final:=room t lt
  have sm : Small b (c+v₁+1):=final.down (by unfold c N editPrice;omega)
  rw [eq] at grow free
  obtain ⟨Z,v₂,r₂,k₂,n₂,s₂,b₂,f₂⟩:=hand (H:=J) sc C weights sock.hand s₁ b₁
    (sp.trans grow) (by omega) ((sock.retAt.trans nc).trans (Nat.le_add_right _ _)) sm
  have fg : Crossed G J:=⟨h₁.main,h₁.aux,fun u hi ho ht=>h₁.same u ht hi ho⟩
  have hold (u:Nat) (l:D+11*physical inp.n≤u) (h:u<X.ix (header a.tab+1)):Z.ix u=Y.ix u:=
    (f₂ u (by omega)).trans (free u l h)
  obtain ⟨scope,size⟩:=enough en meet same
  have dz:=WordContactView.directory (Y:=Z) d₀ (fun i m=>(m₁.lt _ m).trans_le ch.space) scope size
    (fun u l h=>hold _ l (h.trans_le sp))
  refine ⟨Z,J,U,t,_,(r₀.append r₁).append r₂,Nat.add_le_add (Nat.add_le_add k₀ k₁) k₂,pay,
    h₀.chain fg,Track.startAt s₂ (by unfold editPrice;omega) (sock.retAt.trans (Nat.le_add_right _ _)),
    b₂,m₁,up dz (fun _ _=>rfl) (by unfold editPrice;omega) final,n₂,?_,?_⟩
  · rw [f₂ _ (by omega)];exact grow
  intro u lu hu
  exact (hold _ (by omega) hu).trans (kept _ (by omega) (by omega))
#print axioms chain


theorem bankLinear (xs:List Bank.Cmd) (l N:Nat) : Bank.price xs (l*N) ≤ (N+1)*Bank.price xs l := by
  induction xs with
  | nil=>simp [Bank.price]
  | cons x xs ih=>
    rw [Bank.price,Bank.price,Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    unfold Bank.bill
    have h:=Nat.mul_le_mul_left (Tint.load x.code+14) (show l*N+1≤(N+1)*(l+1) by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.mul_comm l];omega)
    rw [Nat.mul_left_comm (Tint.load x.code+14)] at h
    rw [Nat.mul_add (N+1) 2]
    omega

theorem socketLinear (N:Nat):socketCost N≤(N+1)*socketCost 1:=by
  have e:=bankLinear byPointer 5 N
  have g:=bankLinear (Bind.packSlots ingress high) 1 N
  rw [Nat.one_mul] at g
  unfold socketCost sheetPrice loadPrice mountPrice Bind.rate chargeRig WordAudit.Foreign.Weave.lanePrice
  simp only [Nat.mul_one,Nat.one_mul,Nat.mul_add,Nat.add_mul] at e g ⊢
  omega

def unitPrice (a : Recipe .rect (2*k) (4*k+1)) (n:Nat) :=
  1+(Tint.load donor+14)*physical n+(StencilEdit.factor a.tab*(physical n*width n)+1)
def flushPrice (a : Recipe .rect (2*k) (4*k+1)) (n:Nat) :=
  StencilRepeat.fee a (physical n)+256*(physical n)^2
def commonPrice (a : Recipe .rect (2*k) (4*k+1)) (n:Nat) :=
  (physical n+1)*(socketCost 1+costWalk+51)+FieldCPU.prep a n

theorem localCharge (a : Recipe .rect (2*k) (4*k+1)) (n lost t : Nat) :
    editPrice a n lost t ≤ commonPrice a n + (1+2*lost)*unitPrice a n + t*flushPrice a n :=by
  have h:=socketLinear (physical n)
  unfold editPrice chargeAt sweepRate tariffs rankBill commonPrice unitPrice flushPrice maskCharge
  rw [Nat.zero_mul,Nat.add_mul 1,Nat.one_mul,Nat.mul_add (physical n+1) _ 51,
    Nat.mul_add (physical n+1) (socketCost 1)]
  omega
#print axioms localCharge


/-- A fixed ROM certificate. No field element, sheet, donor, requested pivot, target
block, physical label assignment or direction appears in the type of this layout. -/
structure Board (a:Recipe .rect (2*k) (4*k+1)) (b n p ret N:Nat) (prog:List Code) where
  rail : Carriage a.tab b n p N prog
  front : List Code
  back : List Code
  ex : Exits
  exit : Nat
  image : prog=fullProgram a front ex exit back
  attach : ∀rev, rail.drive.nextPC rev=maskPC a front ex exit (.attach rev)
  upper : ∀rev,producer a (headPC front ex exit) rev true≤n
  rankAt : FieldCPU.entry a (headPC front ex exit) .rank≤n
  before : List Code
  after : List Code
  returnPC : ex.edit .rank=before.length
  effects : prog=before++lung a before.length (before.length+len a)++after
  hand : Site prog (StencilCode.block reload) (before.length+len a) ret
  fit : before.length+len a≤n
  done : ret≤n

theorem seatsAt (z:Board a b n p ret N prog) (sn:Small b n)
    (ch:Charge s i j r name top N D₁ E₅):
    Nonempty (Socket a b n (z.rail.drive.nextPC (revAt s.line r)) ret prog s i j r name top) :=by
  obtain ⟨put,site,rank⟩:=Portal.Track.three (s:=s.line) (a:=a) (front:=z.front) (out:=z.ex)
    (exit:=z.exit) (back:=z.back) ch.fit
  rw [←z.image] at put site rank
  rw [z.returnPC] at rank
  have seated:=seats a z.before z.after (z.before.length+len a) (sn.down z.fit)
  rw [←z.effects] at seated
  have le:=z.fit
  have one : producer a (headPC z.front z.ex z.exit) (entryKey s i j r).rev (entryKey s i j r).border≤n:=by
    rw [ch.fit.signed];exact z.upper _
  rw [z.attach]
  unfold len at le
  exact ⟨⟨_,_,_,_,_,_,put,site,rank,seated,z.hand,by omega,by omega,
    by unfold colPc;omega,z.fit,z.done,one,z.rankAt⟩⟩
#print axioms seatsAt
end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track

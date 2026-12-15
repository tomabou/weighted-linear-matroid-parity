import WordGiftMotion
import WordGiftCommit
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

def branch (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (ex : Exits) (exit : Nat) (rev : Bool) :=
  maskPC a front ex exit (.project rev)

def lane (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (ex : Exits) (exit p : Nat) (e : Feed) :=
  engrave a.tab p e (branch a front ex exit true) (branch a front ex exit false)

structure Inside (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (ex : Exits) (exit n : Nat) : Prop where
  mask : ∀r,branch a front ex exit r≤n
  first : ∀r,producer a (headPC front ex exit) r false≤n
  rank : FieldCPU.entry a (headPC front ex exit) .rank≤n
  done : ex.edit .rank≤n

def rankBill (a : Recipe .rect (2*k) (4*k+1)) (n t : Nat) :=
  StencilEdit.factor a.tab*(physical n*width n)+1+
    t*(StencilRepeat.fee a (physical n)+256*(physical n)^2)

theorem bill (a : Recipe .rect (2*k) (4*k+1)) (n t : Nat) (J : Spec)
    (s z : Frontline F P) (name : Nat→Nat) :
    quoteEdit a (physical n) (width n) (J.op s z name) t=rankBill a n t:=by
  change 1*_+0*_+_=_
  rw [Nat.one_mul,Nat.zero_mul,Nat.add_zero];rfl

def bound (a : Recipe .rect (2*k) (4*k+1)) (e : Feed) (n t : Nat) :=
  price e (physical n)+maskCharge n+prep a n+rankBill a n t

theorem execute (r₀ : FrameIn a.tab inp sc s name S X H n top Q V M D₀ m K)
    (d : Display C x X σ n) (fixed : Const H.env)
    (wts : Ix b→Word b) (buf : Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (high : directory a.tab inp.n+16*physical inp.n≤X.ix (header a.tab+1))
    (head : Small b (header a.tab+5))
    (loc : Lines b p (lane a front ex exit p e) prog) (pos : σ.pc.val=p)
    (eq : prog=fullProgram a front ex exit back) (inside : Inside a front ex exit n)
    (pre : Start prog inp (pack x X pc) n)
    (mtn : Motion s.line dst rev i j l)
    (v : Values H (name (proj rev i j l).row) (name (proj rev i j l).col) (name l) rev e)
    (room : Small b (n+bound a e inp.n 1)) :
    ∃Z G U t cost,
      Run C (env C inp wts) prog ⟨σ,H⟩ (.step (state C G (pack x Z (ex.edit .rank)))) cost ∧
      cost≤bound a e inp.n t ∧ t*(width inp.n)+FiveStore.width U≤FiveStore.width S+1 ∧
      Hold H G ∧ Start prog inp (pack x Z (ex.edit .rank)) (n+cost) ∧
      Buffer a.tab U (physical inp.n) (width inp.n) (directory a.tab inp.n) Z ∧
      Model dst name top U ∧
      Directory b (n+cost) (directory a.tab inp.n) (physical inp.n) Z dst name ∧
      X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      (∀u,directory a.tab inp.n+11*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u):=by
  let J:=proj rev i j l
  let N:=physical inp.n
  let D:=directory a.tab inp.n
  have live:=r₀.en.reached.authorized.1.state.mounted.st.armed.ready.live
  have sp:=live.sparse
  have agree:=mtn.toStill.agree r₀.model.toIndexed
  have f:=mtn.fits r₀.model.toIndexed r₀.small
  have flag : J.border=false:=f.signed
  have rc:=sp.2 _ _ mtn.ok.pivot
  have sm (u : Nat) (mu : u∈s.line.desk.shelf.axes) : name u<N:=
    Nat.lt_of_lt_of_le (r₀.model.lt u mu) r₀.small
  have lo : 30<D+9*N:=by have:=StencilQuiet.low a.tab;unfold D directory;omega
  have fit : Small b (n+chargeRig N):=by
    unfold bound price at room; exact room.down (by unfold N;omega)
  have ad : (if rev then branch a front ex exit true else branch a front ex exit false)≤n:=by
    split <;> exact inside.mask _
  obtain ⟨Y,G,q,path,len,h,pre₀,b₀,rig,mr,mc,save,_⟩:=writeRig (I:=env C inp wts)
    d fixed buf high lo pre head loc pos v
    (sm _ (List.mem_append_left _ rc.1)) (sm _ (List.mem_append_right _ rc.2))
    (sm _ mtn.item) flag name ad fit
  have dest : (if rev then branch a front ex exit true else branch a front ex exit false)=
      maskPC a front ex exit (.project rev):=by cases rev <;>rfl
  rw [dest] at path pre₀
  obtain ⟨U,t,out,_,model,step,lt⟩:=mtn.outcome r₀.model sp buf.small
  obtain ⟨ready,_,_,_,_,act⟩:=r₀.en.reached.authorized
  have count : s.line.desk.shelf.axes.length≤N:=by
    have dims:=WordAudit.sizes r₀.en.legal
    have w : s.line.desk.shelf.axes.length≤6*PortController.grand inp:=(ready.state.bounded act).2
    unfold N;omega
  have axes:=(WordOrbit.Packed.high r₀.en.legal r₀.en.reached).2
  have dirY:=mtn.toStill.direct (WordContactView.directory (Y:=Y) r₀.dir sm axes count
    (fun i hi _=>save i (by have:=r₀.dir.lo;omega)))
  have p₁ : producer a (headPC front ex exit) J.rev J.border≤n:=by rw [flag];exact inside.first _
  have enough : Small b (n+bound a e inp.n t):=by
    unfold bound rankBill at *
    exact room.down (by have q:=Nat.mul_le_mul_right (StencilRepeat.fee a (physical inp.n)+256*(physical inp.n)^2) lt;omega)
  obtain ⟨put,site,rank⟩:=Portal.Track.three (s:=s.line) (a:=a) (front:=front) (out:=ex)
    (exit:=exit) (back:=back) f
  rw [←eq] at put site rank
  obtain ⟨Z,g,run,fee,bf,st,grow,kept⟩:=Portal.Track.commit sc C G wts put site rank sp r₀.model
    agree mtn.ok f dirY rig b₀ r₀.small mr mc pre₀ p₁ inside.rank out inside.done
    (by rw [bill];unfold bound at enough;exact enough.down (by omega))
  rw [bill] at fee
  have le : q+g≤bound a e inp.n t:=by unfold bound;omega
  have ar : (header a.tab+1)≤31 ∨ 31≤header a.tab+1:=by omega
  have guarded:=save (header a.tab+1) (by unfold header RollRowRoute.fence RollRowRoute.bank;omega)
  have trail (u : Nat) (lo : D+11*N≤u) (hi : u<X.ix (header a.tab+1)) : Z.ix u=X.ix u:=
    (kept _ lo (by rw [guarded];exact hi)).trans (save _ (by have h:=r₀.dir.lo;unfold D N at lo;omega))
  have dirZ:=WordContactView.directory (Y:=Z) r₀.dir sm axes count
    (fun i low hi=>trail i low (by omega))
  exact ⟨Z,G,U,t,q+g,path.append run,le,step,h,Track.startAt st (by omega)
    (inside.done.trans (by omega)),bf,model,mtn.toStill.direct (raiseDir (s:=s) dirZ (by omega)
      (enough.down (by omega))),by rw [guarded] at grow;exact grow,trail⟩

#print axioms execute
end Flow
end WordRAM.Native.Consult.Track

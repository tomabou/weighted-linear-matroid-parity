import WordGiftIssue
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

theorem Ports.shown (h : Ports σ τ r c l) (v : Shown C x T N D X σ n)
    (sr : r≤n) (sc : c≤n) (sl : l≤n) (narrow : 30<X.ix (header T+1)) :
    Shown C x T N D X τ n:=by
  refine ⟨?_,h.data.trans v.data,h.out.trans v.out,?_⟩
  · intro i si pin
    have low:=StencilQuiet.low T
    exact (h.fixed _ si (by unfold pinned at pin;omega) (by unfold pinned at pin;omega)
      (by unfold pinned at pin;omega)).trans (v.keep _ si pin)
  intro i si
  by_cases u:i=22
  · subst i;rw [h.row];exact sr
  by_cases z:i=23
  · subst i;rw [h.col];exact sc
  by_cases t:i=15
  · subst i;rw [h.target];exact sl
  rw [h.fixed _ si u z t];exact v.low _ si

theorem ready (v : Display C x X σ n) (dim : X.ix 1=N)
    (high : D+16*N≤X.ix (header T+1)) (low : 30<D+9*N)
    (h : Mounted (index σ) δ D N)
    (eq : ∀i,Small b i→index τ i=δ i)
    (u : Ports τ υ r c l)
    (flat : J₀'.border=false) (Ω : Nat→Nat)
    (small : Small b (header T+5)) :
    Rig (liftTape X υ) T N D N l Ω J₀' ∧
      (liftTape X υ).ix 22=r ∧ (liftTape X υ).ix 23=c:=by
  have bound : 30<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have atI (i : Nat) (si : i≤header T+5) : (liftTape X υ).ix i=index υ i:=
    ite_eq_left (small.down si)
  have a (i : Nat) (si : i≤header T+5) (x : i≠22) (y : i≠23) (z : i≠15) :
      (liftTape X υ).ix i=δ i:=
    (atI i si).trans ((u.fixed _ (small.down si) x y z).trans (eq i (small.down si)))
  have p : (liftTape X υ).ix (header T+1)=X.ix (header T+1):=
    (a _ (by omega) (by omega) (by omega) (by omega)).trans
      ((h.same _ (by unfold aside;omega)).trans (v.fixed _ (small.down (by omega)) (.inr (.inr (by omega)))))
  have q : (liftTape X υ).ix 1=N:=
    (a _ (by omega) (by decide) (by decide) (by decide)).trans
      ((h.same _ (by unfold aside;decide)).trans ((v.fixed _ (small.down (by omega)) (.inl (by decide))).trans dim))
  have first : (liftTape X υ).ix 27=D+9*N:=(a _ (by omega) (by decide) (by decide) (by decide)).trans h.first
  have last : (liftTape X υ).ix 30=D+10*N:=(a _ (by omega) (by decide) (by decide) (by decide)).trans h.last
  have row : (liftTape X υ).ix 16=D+11*N:=(a _ (by omega) (by decide) (by decide) (by decide)).trans h.row
  refine ⟨⟨⟨by omega,by omega,by omega⟩,by unfold WordField.Painter.base;omega,by omega,q,
    (a _ (by omega) (by decide) (by decide) (by decide)).trans h.cap,
    (atI _ (by omega)).trans u.target,?_,?_⟩,
    (atI _ (by omega)).trans u.row,(atI _ (by omega)).trans u.col⟩
  · rw [Spec.tipSlot,flat];exact (a _ (by omega) (by decide) (by decide) (by decide)).trans h.tip
  rw [Spec.budSlot,flat];exact (a _ (by omega) (by decide) (by decide) (by decide)).trans h.bud

def price (e : Feed) (N : Nat):=chargeRig N+tariff e N

def engrave (T : TensorBlocks.Table) (p : Nat) (e : Feed) (a₀ a₁ : Nat) :=
  emit (installRig (header T)) p ++ enter (p+WordAudit.Foreign.Weave.width (installRig (header T))) e a₀ a₁

theorem writeRig (d : Display C x X σ n) (fixed : Const H.env)
    (buf : Buffer T S N w D X) (high : D+16*N≤X.ix (header T+1)) (low : 30<D+9*N)
    (a : Start prog inp (pack x X pc) n) (head : Small b (header T+5))
    (site : Lines b p (engrave T p e a₀ a₁) prog) (pos : σ.pc.val=p)
    (read : Values H r c l rev e) (sr : r<N) (sc : c<N) (sl : l<N)
    (flat : J₀'.border=false) (Ω : Nat→Nat)
    (ret : (if rev then a₀ else a₁)≤n) (room : Small b (n+chargeRig N)) :
    let target:=if rev then a₀ else a₁
    ∃Z G t,Run C I prog ⟨σ,H⟩ (.step (state C G (pack x Z target))) t ∧
      t≤price e N ∧ Hold H G ∧ Start prog inp (pack x Z target) n ∧
      Buffer T S N w D Z ∧ Rig Z T N D N l Ω J₀' ∧ Z.ix 22=r ∧ Z.ix 23=c ∧
      (∀i,31≤i→Z.ix i=X.ix i) ∧ Z.mem=X.mem:=by
  intro target
  obtain ⟨f,g⟩:=Sweep.split site
  rw [WordAudit.Foreign.Weave.span] at g
  obtain ⟨τ,t,path,le,q,⟨δ,h,eq⟩,view,left⟩:=Bridge.mounted (I:=I) (H:=H)
    d buf high a head f pos room
  have hi : D+16*N≤n:=high.trans (a.moves.2 _)
  have sn:=room.down (show n≤n+chargeRig N by omega)
  obtain ⟨υ,G,m,path',le',k,ports⟩:=send (C:=C) (I:=I) (σ:=τ)
    g fixed read (sn.down (by omega)) sr sc sl
  have back : atPC τ H (p+WordAudit.Foreign.Weave.width (installRig (header T)))=⟨τ,H⟩:=by
    rw [←q];simp only [atPC,Ordinary.go,show idx b τ.pc.val=τ.pc from Fin.ext (idx_eq τ.pc.isLt)]
  rw [back] at path'
  obtain ⟨rig,z,y⟩:=ready d buf.live.factors.dim high low h eq ports flat Ω head
  have seen:=ports.shown view (by omega) (by omega) (by omega) (by omega)
  have shown : Shown C x T N D X (Ordinary.go υ target) n:=⟨seen.keep,seen.data,seen.out,seen.low⟩
  have st:=Track.startAt (p:=target) a (Nat.le_refl _) ret
  obtain ⟨post,start,table⟩:=Arena.unpack shown (idx_eq (sn.down ret)) st buf
  let Z:=liftTape X υ
  have same : state C G (pack x Z target)=atPC υ G target:=by unfold state;rw [show lower b C (pack x Z target)=Ordinary.go υ target from post];rfl
  refine ⟨Z,G,t+m,by rw [same];exact path.append path',Nat.add_le_add le le',k,start,table,rig,z,y,?_,rfl⟩
  intro i li
  change (if i<2^b then index υ i else X.ix i)=_
  split
  next si=>exact (ports.fixed _ si (by omega) (by omega) (by omega)).trans (left i si li)
  rfl

#print axioms writeRig
end Flow
end WordRAM.Native.Consult.Track

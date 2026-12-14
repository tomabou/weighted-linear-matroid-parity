import PortMaskStamp
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One card, with the copy, side counts, label assignment and
both orientation bits evaluated by the same literal command. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}
open PortChart.Replay (hop jumped hopRun)

variable {E₀ : Nat}
variable {freshen : Bool} {p₀ : Nat×Nat}
variable {J' D' J₁ D₁ : Nat} {f : Nat→Gate Nat}

structure Edit (N M J J' D D' : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀i,(i<11 ∨ i=22 ∨ 49≤i) → (i<M ∨ M+N≤i) → (i<J ∨ J'≤i) →
    (i<D ∨ D'≤i) → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Edit.refl (x : Ctrl F P) : Edit N M J J D D x x :=
  ⟨fun _ _ _ _ _=>rfl,rfl,rfl,rfl⟩

theorem Edit.join (h : Edit N M J J₁ D D₁ x y) (g : Edit N M J₁ J' D₁ D' y z)
    (l : J≤J₁) (r : J₁≤J') (a : D≤D₁) (b : D₁≤D') : Edit N M J J' D D' x z :=
  ⟨fun i s e q w=>(g.keep i s e (by omega) (by omega)).trans
    (h.keep i s e (by omega) (by omega)),g.field.trans h.field,g.val.trans h.val,g.res.trans h.res⟩

theorem Edit.house (g : Edit N M J J' D D' x y) (a : House N M T U n w X Y x)
    (lo : T+2*N≤J) (hi : T+2*N≤D) : House N M T U n w X Y y := by
  have floor:=a.lo
  have mid:=a.mid
  have bank:=a.bank
  exact a.keep (fun i l h=>g.keep _ (by omega) (by omega) (by omega) (by omega))
    (g.keep _ (by decide) (by omega) (by omega) (by omega))

structure Draft (N n k J D : Nat) (w : Books P) (x : Ctrl F P) : Prop where
  key : x.index J=k
  ptr : x.index (J+3)=D
  raw : ∀i<N,x.index (D+i)=(w.sets k i).toNat
  valid : k+n<N/2

structure Full (N M J D : Nat) (p : Gate Nat) (x : Ctrl F P) : Prop where
  tip : x.index J=PortTwin.tip p
  bud : x.index (J+1)=PortTwin.bud p
  mode : x.index (J+2)=(!p.tipRow).toNat
  ptr : x.index (J+3)=D
  work : x.index (J+6)=M
  source : ∀i<N,x.index (D+i)=(inside p i).toNat
  row : p.row<N
  col : p.col<N

theorem Full.keep (q : Full N M J D p x) (a : ∀i,J≤i → i<J+7 → y.index i=x.index i)
    (b : ∀i,D≤i → i<D+N → y.index i=x.index i) : Full N M J D p y :=
  ⟨(a _ (by omega) (by omega)).trans q.tip,(a _ (by omega) (by omega)).trans q.bud,
    (a _ (by omega) (by omega)).trans q.mode,(a _ (by omega) (by omega)).trans q.ptr,
    (a _ (by omega) (by omega)).trans q.work,fun _ l=>(b _ (by omega) (by omega)).trans
      (q.source _ l),q.row,q.col⟩

def process (freshen : Bool) := (single ;;ₚ choose freshen) ;;ₚ stamp

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem processRun (sc : Scalars P) (u : Input F P)
    (a : House N M T U n w X Y x) (q : Head N M T U n J E E₀ x)
    (lo : T+2*N≤J) (hi : J+7≤D) (d : Draft N n k J D w x)
    (h : Models w n X Y freshen k p) :
    ∃y,Runs sc u (process freshen) x y (38*N+55) ∧ Edit N M J (J+7) D (D+N) x y ∧
      Head N M T U n (J+7) E E₀ y ∧ Full N M J D p y := by
  have floor:=a.lo
  have mid:=a.mid
  have bank:=a.bank
  obtain ⟨v,r,c⟩:=singleRun sc u a q lo d.ptr hi d.raw
  have house:=c.house a (by omega)
  have j := (c.back.keep J (by omega) (by omega) (by omega)).trans d.key
  have m := (c.back.keep (J+3) (by omega) (by omega) (by omega)).trans d.ptr
  obtain ⟨z,b,f,g,s⟩:=chooseRun sc u house c.head lo hi j m c.data c.rows c.cols d.valid h
  obtain ⟨y,o,written⟩:=stampRun sc u (by omega) g.cursor g.work s
  have lim:=h.bound a.raw d.valid
  refine ⟨y,((r.seq b).seq o).mono (by omega),⟨?_,written.field.trans (f.field.trans c.back.field),
    written.val.trans (f.val.trans c.back.val),written.res.trans (f.res.trans c.back.res)⟩,
    written.head g (by omega),written.tip,written.bud,written.mode,
    (written.keep _ (by omega) (by omega)).trans ((f.keep _ (by omega)).trans m),
    written.work,?_,lim.1,lim.2⟩
  · intro i l t p q
    exact (written.keep _ (by omega) (by omega)).trans ((f.keep _ l).trans (c.back.keep i l t q))
  intro i lt
  rw [written.keep _ (by omega) (by omega),f.keep _ (by omega),c.data i lt,h.mask]

#print axioms processRun
end Masks
end PortTwin

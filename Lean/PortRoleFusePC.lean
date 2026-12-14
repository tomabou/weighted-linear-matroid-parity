import PortRoleJoint

/-! Reuse the precise paid fold/retire displacement for the
augmented program, charging every added index instruction. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open PortScanArena (Guard Arena mark)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p R : Nat}


open PortArm (Directory Marked Window)
open PortArm.Donor (Stage Tagged Parcel)
open PortChart.Exit.Sweeper (Complete)
open PortChart.Exit.Sweeper.Evict (roster Trace Stable paired observed)
open PortChart.Exit (Network Books)
open ForestLine.Executable.Desk (Response)
open PortScanArena (location)
open StencilPort (header)
open PortPulseRetire (retired)
variable {ds : List Nat} {post : Store F} {w : Books P} {γ : Nat}

open PortPrefix (size spent diff Extends)
open PortTracked (front back body)
open PortNativePC (install beginAt segment)
open PortDispatchSteps (total)
open PortController (step)
open PortPulseRetire (edge)
variable {reject ret done c deg : Nat} {left right gap tail : Program} {price : Cmd}
open PortPulse (Archive Names waiting book renameAt)
open PortChart.Exit (OpenPhase)
open PortChart.Exit.Sweeper (Clear)
variable {archive : Archive}

open PortClip (opening normalFee whole joint action issued pending released site Encounter
  BatchFrame Settled Offered Pressed Circuit normalBatch painted)
open PortClip (append receipt)
open PortClip (composite)
omit [LT P] [DecidableEq P] [Std.LawfulOrderLT P] in
theorem pressPaid {b : Nat} {op : FiveStore.Op F} {bill : PhaseMachine.Bill}
    (a : Recipe .rect (2*l) (4*l+1)) (hn : 0<u.n) (hc : PortArmPay.minimum a≤c)
    (deg : Nat) (one : FiveStoreBudget.credit op=1)
    (invoice : PortRankLedger.Billed u.n v (retired (append v op b) ds γ) bill) :
    1084*physical u.n+212+whole a u.n ds.length (normalFee a u.n b) γ+1 ≤
      PortBill.cost bill (PortResidual.tariff a c deg u.n) := by
  have main := PortArmPay.normal a hn hc deg one invoice
  have part := PortArmPay.costPart (PortArmPay.due invoice one) u.n
    (StencilRepeat.fee a (physical u.n)) c deg
  have d : 2400≤c := by unfold PortArmPay.minimum at hc;omega
  have w := Nat.le_mul_of_pos_right (physical u.n) (FiveBound.width_pos hn)
  have h : 2400*physical u.n ≤ PortBill.cost bill
      (PortFuel.prices u.n c deg (StencilRepeat.fee a (physical u.n))) :=
    Nat.le_trans (Nat.le_trans (Nat.mul_le_mul d
      (show physical u.n≤physical u.n*width u.n+b*((physical u.n)^2+StencilRepeat.fee a (physical u.n))
        by omega)) (Nat.le_add_right _ _)) part
  rw [PortResidual.tariff,PortDispatchSteps.split]
  unfold PortDispatchLedger.kernel
  have e : 1084*physical u.n+212≤2400*physical u.n := by unfold physical;omega
  omega

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem returned (h : Fused t u R d S v s x y r q k ys archive sc A rs E f w i j)
    (done : Nat) : Fused t u R d S v s x (jump y done) r q k ys archive sc A rs E f w i j := by
  obtain ⟨m,q,a,b,c⟩ := h.1
  exact ⟨⟨m,q,a.returned done,b,c⟩,h.2⟩

def pressSite (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd)
    (left : Program) (done : Nat) (right : Program) :=
  install a price left (press a) done right

theorem fusePC (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd)
    (reject ret done : Nat) (left right gap tail : Program)
    (h : Encounter a.tab u R d S v s x r q xs archive sc A rs E f w i j)
    (wide : 128≤header a.tab) (old : Words u.n R x f.desk)
    (pc : x.pc=beginAt a price left) (hc : PortArmPay.minimum a≤c) (deg : Nat) :
    let ds := released u f i j
    let program := pressSite a price left done right
    ∃ k ys p mid b post γ, let op := action s q f i j k p
      let next := retired (append v op b) ds γ
      xs=k::ys ∧ (site q f i j k).stem=some p ∧
      FiveStoreBudget.tick (width u.n) s op=some (mid,b) ∧
      Trace (width u.n) mid ds post γ ∧ size v<size next ∧
      PortNative.Step a ret (front a price reject program)
        (back a price reject ret program gap tail)
        sc u c deg v next (diff (spent u.n next) (spent u.n v)) x
        (fun y=>y.pc=done ∧ Fused a.tab u R d S next post x y r q k ys archive sc A rs E f w i j) := by
  intro ds program
  obtain ⟨k,ys,p,mid,b,post,γ,y,stock,stem,run,tick,trace,cert,out⟩ := pressRun a h wide old
  obtain ⟨m,e,cap⟩ := segment a price reject ret done left right gap tail run pc
  let op := action s q f i j k p
  have one : FiveStoreBudget.credit op=1 := rfl
  have ext := composite v op ds b γ
  have hn := Nat.lt_of_lt_of_le h.prepared.loaded.space.legal.1 h.prepared.loaded.space.legal.2
  have pay := pressPaid (v:=v) (ds:=ds) (γ:=γ) (b:=b) a hn hc deg one (Or.inl rfl)
  exact ⟨k,ys,p,mid,b,post,γ,stock,stem,tick,trace,ext.2,.embedded cert ext.1 e
    (Nat.le_trans cap pay) ⟨rfl,returned out done⟩⟩


#print axioms pressPaid
#print axioms returned
#print axioms fusePC

end PortRole

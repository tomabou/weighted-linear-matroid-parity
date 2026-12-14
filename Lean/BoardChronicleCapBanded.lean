import BoardChronicleCapDense
namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortPivot (Bid)
open PortPrefix (Book)
open FiveStore (Store)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortChart.Exit.SignedSweep (populateVia populatedVia Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (View)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.SignedSweep (ring ringFee Pulse)
open PortChart.Exit.RoundState.Rotor (Tracked)
open PortOuterDebit (put)
open BoardCalendar (Sample Log)
open ParityGuard (Closed)
open ParityPrice (Lex)
open PortChart.Exit.Reopen (bud)
variable {y z : Ctrl F P} {δ : Lex P} {e : Store F} {D : Job F P}
  {d : PortLedger.Record} {g : Awake t sc u V x}

open StencilPort (header)
open PortChart.Exit.SignedSweep (Observed runView)
open PortCue (sweptBook)
open PortOwnerView (reshape)
variable {label : Nat→Nat}

open PortChart.Exit.Chronicle (Cash Tail Journal)
open PortPrefix (Extends size diff spent)
open RoundState.Rotor (Debit)
variable {l:Log F P} {pts:List (Sample F P)}


open Selection (Owned Index)
open PortOwnerView (Fence Cached)
open PortGauge.Reroll (control controlEq)
open PortGauge.Trim.Yard (roof fence gap endBox facts vault)
open PortGauge.Trim.Yard.Files (zeroCell priceAt)
open PortEpoch.Physical.Reader.Clean (Available stripe Dense)
open PortFreshBank (Stored Loaded)
variable {xs:List Nat}

open PortChart.Exit.Chronicle (tileRequest dust AllChildren AllSeats Finished)
open PortChart.Exit.Station (forgetKey)
open PortController (grand)
open Physical.Reader (Valid)
open Selection (Secure)
variable {i k:Nat} {o:Ctrl F P} {ys:List Nat} {p:Pocket F P} {E:PortLedger.Record}
  {q:AwakeToll g y z e δ}

open PortOwnerView.Arm (Parcel stable depart)
open PortOwnerView.Machine (Posted release)
open PortEpoch.Physical.Door (listCmd listFee ListFrame Tableau listRun)


open Selection (SetDown)
open PortController (step)
variable {full:Program} {a:Nat} {w o₁:Ctrl F P} {ask:Nat→Bool}


open PortOwnerView.Arm hiding stripe
open PortSeat (Locked)
open PortGauge.Trim.Yard.Files.Repair.Rise (Slotted)


open PortBatchArchive (Banks)
open ForestLine.Executable (Frontline)

theorem carryArchive {h:Frontline F P} {a:Bid} (old:Flags t u a h x)
    (same:∀i,49≤i→i≤PortFreshBank.top t u+1→i<queueBase t u∨positions t u≤i→y.index i=x.index i) :
    Flags t u a h y := by
  have lo:=PortFreshBank.before t u
  have end₀ : extent t u=positions t u+ParityPriceDigits.count u := rfl
  have end₁ : queueBase t u=flags t u.n+ParityPriceDigits.count u := rfl
  have end₂ : flags t u.n=archive t u.n+6 := rfl
  have end₃ : PortFreshBank.top t u=extent t u+physical u.n+1+PortFreshBank.cap u:=rfl
  have end₄ : positions t u=queueBase t u+2*physical u.n:=rfl
  refine ⟨old.tracked.move ?_ ?_,old.manifest.move ?_,?_⟩
  · intro i m;exact same _ (by omega) (by omega) (.inl (by omega))
  · intro i m;exact same _ (by omega) (by omega) (.inr (by omega))
  · intro i e f;exact same _ (by omega) (by omega) (.inl (by omega))
  rw [same _ (by omega) (by omega) (.inl (by omega))]
  exact old.room

theorem ReleaseSite.indexed (r:ReleaseSite q l o d i ys k p E)
    (prior:Secure g d label pts l (i::ys)) (legal:u.Legal)
    (frame:PortDeep.Frame y o g.R u.n) (wide:128≤header t)
    (bank:PortDeep.Exact u.n g.R o (g.X.pre.shift δ).line.desk (g.X.pre.shift δ).book) :
    ∃ask w,Runs sc u (preDense t) o w (DensePair.fee u.n+
      (1328*(physical u.n)+listFee u.n (g.X.book.cs.reverse.filter ask).length)) ∧
      Banded q w k (i::ys) ask := by
  obtain ⟨o',run,wr,cold,board,cache,hooks,saved,pin⟩:=r.written prior legal frame
  obtain ⟨o₁,exec,st,package⟩:=depart r.release q.hit.event rfl board
    q.reloaded.view.shelf cache hooks saved pin
  obtain ⟨a,b⟩:=q.capShift frame wide bank (st.val.trans wr.values)
  obtain ⟨ask,w,charge,world,panel⟩:=listRun q.reloaded.ready.state.toRoundInvariant
    q.reloaded.view st.ready (package.floor.rebook rfl rfl rfl) package.cached.door
    r.release.mature.1 r.release.mature.2.1 package.ticket package.locked.content a b
  have lo:=r.file.bank.space.nonzero
  have hi:=r.file.bank.space.upper
  have big:=Nat.mul_le_mul_left (physical u.n) lo
  rw [Nat.mul_comm (physical u.n) 64] at big
  have low:=PortGauge.Trim.Yard.low r.file.plan.space
  have ct:=controlEq t u.n
  have area:=prior.area
  have qu:=PortFreshBank.before t u
  have off:positions t u=queueBase t u+2*physical u.n:=rfl
  have stop:PortFreshBank.top t u=PortFreshBank.base t u+1+PortFreshBank.cap u:=rfl
  have keep (j:Nat) (pos:49≤j) (h:j≤g.R∨stripe u.n g.R≤j∧j<stripe u.n g.R+physical u.n)
      (ok:j<queueBase t u∨positions t u≤j) : w.index j=o'.index j :=
    (world.keep _ (by omega) (by omega)).trans
      (st.keep _ (by omega) (by unfold PortOwnerView.Fence PortOwnerView.index;unfold stripe at h;omega))
  refine ⟨ask,w,run.seq (exec.seq charge),⟨o',o₁,st,package,world,panel⟩,
    ⟨cold.toDense.move ?_,?_⟩,?_,prior.slotted,?_,?_⟩
  · intro j hj hk
    exact keep _ (by unfold stripe at hj;omega) (Or.inr ⟨hj,hk⟩) (by unfold stripe at hj;omega)
  · exact (keep _ (by omega) (Or.inl area) (by omega)).trans cold.pointer
  · rw [world.res,st.res,wr.result,frame.res,q.result,prior.empty]
  · apply (q.hit.device.strips q.reloaded.strips).copy
    intro j lo₁ hi₁
    change g.R+32*physical u.n≤j at lo₁
    change j<g.R+48*physical u.n at hi₁
    exact (world.keep _ (by omega) (by omega)).trans
      ((st.keep _ (by omega) (by unfold PortOwnerView.Fence PortOwnerView.index;omega)).trans
      ((wr.keep _ (by omega) (by unfold stripe;omega) (by unfold stripe;omega)).trans
      (frame.ix _ (by omega))))
  have banks : Flags t u g.bid g.X.pre.line y := q.hit.device.flags q.reloaded.flags
  apply carryArchive banks
  intro j pos small sound
  exact (keep _ pos (Or.inl (by omega)) sound).trans
    ((wr.keep _ (by omega) (by unfold stripe;omega) (by unfold stripe;omega)).trans
      (frame.ix _ (by omega)))

theorem Banded.relocated (h:Banded q w k xs ask) (a:Nat) :
    Banded q (jump w a) k xs ask := by
  obtain ⟨o',o₁,row⟩:=h.opened
  exact ⟨⟨o',o₁,row.relocated _⟩,⟨⟨h.available.raw,h.available.small⟩,h.available.pointer⟩,
    h.empty,h.slot,h.strips.copy (fun _ _ _=>rfl),carryArchive h.flags (fun _ _ _ _=>rfl)⟩

theorem ReleaseSite.listedPlus (r:ReleaseSite q l o d i ys k p E)
    (prior:Secure g d label pts l (i::ys)) (legal:u.Legal)
    (frame:PortDeep.Frame y o g.R u.n) (wide:128≤header t)
    (bank:PortDeep.Exact u.n g.R o (g.X.pre.shift δ).line.desk (g.X.pre.shift δ).book)
    (atTop:SetDown (preDense t).emit full a) (entry:o.pc=a) :
    ∃ask w j,Segment (step full sc u) o w j ∧ w.pc=a+((preDense t).emit a).length ∧
      j≤DensePair.fee u.n+(1328*physical u.n+listFee u.n (g.X.book.cs.reverse.filter ask).length) ∧
      Banded q w k (i::ys) ask := by
  obtain ⟨ask,next,h,ok⟩:=r.indexed prior legal frame wide bank
  obtain ⟨j,run,price⟩:=atTop.invoke entry h
  exact ⟨ask,_,j,run,rfl,price,ok.relocated _⟩

#print axioms carryArchive
#print axioms ReleaseSite.indexed
#print axioms Banded.relocated
#print axioms ReleaseSite.listedPlus
end PortEpoch.Later


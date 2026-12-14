import BoardChronicleCapCarry
import PortOwnerParcelTurn
import PortChartGaugeMapSource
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


open PortEpoch.Physical.Door (Ticket)
open PortChart.Exit.Doorway (Staged Sites sites)
open Selection (Band)
open PortOwnerView (Paired)



open PortEpoch.Physical.Door (Switched locker)
open PortScanArena (Arena limit)
open PortGauge.Reroll (orderBound)
variable {v:Ctrl F P} {s₁:Store F}
theorem Collar.via (h:Collar g δ k z) (legal:u.Legal) (area:control t u.n+17≤g.R)
    (st:Arena t u g.R z)
    (m:PortEpoch.Physical.Door.Switched t u g.R s₁ z v g.X.book k g.r) : Collar g δ k v := by
  have hi:=st.above
  have safe:=st.safe
  have valid:=(orderBound legal t).2.2
  have mask:=g.file.bank.space.upper
  have n:=g.file.bank.space.nonzero
  have nb:=Nat.mul_le_mul_left (physical u.n) n
  rw [Nat.mul_comm (physical u.n) 64] at nb
  have ar:=PortFreshBank.before t u
  have sm:=PortRoster.bounds t u
  have big:=(PortRoster.regions t u).manifest
  have big':=(PortRoster.regions t u).flags
  have roomy:=PortOwnerView.Arm.ceiling g.R (Nat.lt_of_lt_of_le legal.1 legal.2.1)
  have fixed (i:Nat) (l:archive t u.n≤i) (u₀:i<g.R+298*physical u.n+4)
      (away:i<extent t u ∨ extent t u+64*u.n≤i) : v.index i=z.index i := by
    obtain ⟨_,left,right⟩:=m.via
    exact (right.keep _ (by omega) away).trans
      (left.fixed i l (by omega) (.inl u₀))
  have cold (j:Nat) (a:stripe u.n g.R≤j) (b:j<stripe u.n g.R+physical u.n) :
      v.index j=z.index j:=by
    unfold stripe at a b
    exact m.high st (by unfold locker;omega) (by omega)
  have ctrl:v.index (control t u.n+17)=z.index (control t u.n+17):=
    fixed _ (by omega) (by omega) (.inr (by omega))
  have strips : PortStrips.Preserved u.n g.R z v:=by
    intro j l p;unfold PortStrips.base at l;unfold PortStrips.output at p
    exact fixed _ (by omega) (by omega) (.inr (by omega))
  have endp:=m.ready.2.2.2.2.2.1
  have small (i:Nat) (l:archive t u.n≤i) (e:i<extent t u)
      (_:i<queueBase t u∨positions t u≤i) : v.index i=z.index i:=fixed _ l (by omega) (.inl e)
  have low:=PortFreshBank.before t u
  have end₀ : extent t u=positions t u+ParityPriceDigits.count u := rfl
  have end₁ : queueBase t u=PortChart.flags t u.n+ParityPriceDigits.count u := rfl
  have end₂ : PortChart.flags t u.n=archive t u.n+6 := rfl
  have end₃ : PortFreshBank.top t u=extent t u+physical u.n+1+PortFreshBank.cap u:=rfl
  have end₄ : positions t u=queueBase t u+2*physical u.n:=rfl
  refine ⟨⟨h.available.toDense.move cold,ctrl.trans h.available.pointer⟩,
    endp.trans h.empty,h.slot,h.strips.copy strips,?_⟩
  refine ⟨h.flags.tracked.move ?_ ?_,h.flags.manifest.move ?_,?_⟩
  · intro i m;exact small _ (by omega) (by omega) (.inl (by omega))
  · intro i m;exact small _ (by omega) (by omega) (.inr (by omega))
  · intro i e f;exact small _ (by omega) (by omega) (.inl (by omega))
  exact Nat.le_trans h.flags.room m.ready.2.2.2.2.2.2
#print axioms Collar.via
end PortEpoch.Later


import PortStripsFire
import PortWorldActualDeadlineGap

/-! Clone/stack gap invariant for the unmodified machine. -/
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortClockShift (pair snapshot snapshotRun)
open PortRefresh (fetchRun fetchCost)
open PortLaneProofBill (orient)


open PortGauge.Trim.Yard (vault)
def InPark (n R i : Nat) : Prop :=
  (R+296*physical n≤i ∧ i<R+312*physical n) ∨
  (vault n R≤i ∧ i<vault n R+16*(physical n*physical n))

def Parked (n R : Nat) (x y : Ctrl F P) : Prop :=
  ∀ i, InPark n R i → y.index i=x.index i ∧ y.value i=x.value i

variable {n : Nat}

theorem InPark.left {i : Nat} (p : InPark n R i) (hn : 0<n) :
    R+296*physical n≤i ∧ 128≤i := by
  have big : 64≤physical n := by unfold physical;omega
  have low := (PortGauge.Trim.Yard.facts hn).1
  rcases p with ⟨l,_⟩|⟨l,_⟩
  · omega
  unfold vault at l
  omega

theorem Parked.trans (a : Parked n R x y) (b : Parked n R y z) : Parked n R x z := by
  intro i h
  exact ⟨(b i h).1.trans (a i h).1,(b i h).2.trans (a i h).2⟩

theorem Parked.jump (a : Parked n R x y) (pc : Nat) : Parked n R x ((jump y pc)) :=
  fun i h => a i h

theorem Parked.regs (a : Parked n R x y) (i : Nat)
    (lo : R+296*physical n≤i) (hi : i<R+312*physical n) :
    y.index i=x.index i ∧ y.value i=x.value i := a i (.inl ⟨lo,hi⟩)

theorem Parked.bank (a : Parked n R x y) : PortWorldDeadline.SafeYard n R x y :=
  fun i l h => a i (.inr ⟨l,h⟩)

theorem fireRunGap {e : Nat×Nat} (p : Padded prior y trees) (wide : 128≤header t)
    (marks : PortCold.Sealed y) (won : (FiveScan.run prior.task).winner=some e) :
    ∃ z,Runs D.sc D.u (fire t) y z (fireFee prior) ∧ Hit prior.desk D.u.n e z ∧
      Link t D.u (x.index 2) y z ∧ Shadow D.u.n (x.index 2) y z ∧
      Parked D.u.n (x.index 2) y z := by
  obtain ⟨j,r,k,g⟩ := reserveRun p wide marks
  obtain ⟨c,l,_,winner⟩ := PortWorldDeadline.actualGap k wide
  obtain ⟨decode,val,fee,high,left,right,shield,tape,_,kept⟩ := winner e won
  obtain ⟨d,s,stable,actual⟩ := snapshotRun D.sc D.u high left right
  have same := stable.keep 101 (by decide)
  obtain ⟨z,m,q⟩ := fetchRun D.sc D.u (x:=d) (by omega)
  have read : Link t D.u (x.index 2) j c := by
    refine ⟨shield,fun i lo hi=>tape i lo ?_⟩
    have near : PortRefresh.cold D.u.n (x.index 2)=(zone prior).R :=
      (PortRefresh.reserved (queueBase t D.u) (x.index 2) D.positive).1
    exact Nat.lt_of_lt_of_le hi (Nat.le_of_eq near)
  have snap : Link t D.u (x.index 2) c d :=
    Link.make wide (fun i h=>stable.keep i (by omega)) stable.val stable.field stable.res
  have after : Link t D.u (x.index 2) d z :=
    ⟨⟨fun i m _ _=>q.fix i (by omega) (by omega),fun _ _=>congrFun q.field _,
      fun i k _=>q.vals i (by omega) (by omega),q.res⟩,fun i m _=>q.fix i (by omega) (by omega)⟩
  refine ⟨z,((r.seq l).seq s).seq m,⟨q.pair.trans (actual.trans decode),
    (congrFun q.field 1).trans ((congrFun stable.field _).trans val),?_⟩,
    (((g.link wide).trans read).trans snap).trans after,?_,?_⟩
  · rw [q.cost,same,PortDeadlineMerge.key,stable.val]
    exact fee
  · have hi : 64≤physical D.u.n := by unfold physical;have := D.positive;omega
    have near : PortRefresh.cold D.u.n (x.index 2)=(zone prior).R :=
      (PortRefresh.reserved (queueBase t D.u) (x.index 2) D.positive).1
    intro i a b
    rw [q.vals i (by omega) (by omega),stable.val,shadow k wide won l i (by omega)
      (by rw [←near];unfold PortRefresh.cold;omega),g.val]
  intro i h
  have ge := (h.left D.positive).2
  rw [q.fix i (by omega) (by omega),q.vals i (by omega) (by omega),stable.keep i (by omega),stable.val]
  have a : c.index i=j.index i ∧ c.value i=j.value i := by
    rcases h with ⟨lo,up⟩|⟨lo,up⟩
    · have e := (PortRefresh.reserved (queueBase t D.u) (x.index 2) D.positive).1
      have small : i<(zone prior).R := by
        rw [←show PortRefresh.cold D.u.n (x.index 2)=(zone prior).R from e]
        unfold PortRefresh.cold
        omega
      exact ⟨tape i ge small,shadow k wide won l i (by omega) small⟩
    · exact kept i lo up
  exact ⟨a.1.trans (g.keep i (by omega)),a.2.trans (congrFun g.val i)⟩

#print axioms InPark.left
#print axioms Parked.trans
#print axioms Parked.jump
#print axioms Parked.regs
#print axioms Parked.bank
#print axioms fireRunGap

end PortStrips

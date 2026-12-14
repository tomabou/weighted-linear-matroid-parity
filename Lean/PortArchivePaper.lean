import PortEpochRoute
/-! Simultaneous storage of locator, immutable endpoint sets, and the
adjacent rope area. None of these are in the mutable q-slot interval. -/
namespace PortArchiveRoute
open PortStrips (Node Reach scratch stash stashRun mount resume resumeFee startFee land)
open PortGrowth (Steady Shift)
open PortSeat (Locator Locked)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortGauge.Trim.Yard (vault)
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word sweep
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


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}
open PortAtlas (Cycle)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortGauge.Trim.Yard.Files.Repair.Rise (Slotted)
open PortStrips (Parked State)
variable {addr past : Nat→Nat} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
open PortGauge.Trim.Yard.Files.Repair (Accounted advanceOnly)
open PortGauge.Trim.Yard (vault roof endBox)
open PortSeat (table handle depot)
open PortChart.Exit (OpenPhase)
open PortChart.Exit (Season)
open PortChart.Exit.Reopen (bud)
variable {n e : Nat}

structure Paper (n R : Nat) (x y : Ctrl F P) : Prop where
  ip : ∀i, table n R≤i→i<handle n R+physical n→ y.index i=x.index i
  book : ∀i, depot n R≤i→i<vault n R+6*(physical n*physical n)→y.index i=x.index i

theorem Paper.trans (a : Paper n R x y) (b : Paper n R y z) : Paper n R x z :=
  ⟨fun i l h => (b.ip i l h).trans (a.ip i l h),fun i l h => (b.book i l h).trans (a.book i l h)⟩

theorem Paper.parked (a : Parked n R x y) (pos : 0<n) : Paper n R x y := by
  have big : physical n≤physical n*physical n :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide : 0<64) pos)
  constructor
  · intro i l r
    unfold table at l
    unfold handle at r
    exact (a.bank i (by omega) (by omega)).1
  intro i l r
  unfold depot at l
  exact (a.bank i (by omega) (by omega)).1

theorem Paper.paid (a : Accounted x y n R e) (pos : 0<n) : Paper n R x y := by
  have s := PortGauge.Trim.Yard.Files.space pos a.short R
  have big := Nat.mul_le_mul_left (physical n) s.nonzero
  rw [Nat.mul_comm (physical n) 64] at big
  have := s.nonzero
  have := s.upper
  constructor
  · intro i l _
    unfold table at l
    exact a.ix i (by omega) (by omega) (by omega)
  intro i l _
  unfold depot at l
  exact a.ix i (by omega) (by omega) (by omega)

theorem Paper.locator (a : Paper n R x y) (l : Locator x n R) : Locator y n R :=
  l.transport (fun i h e => a.ip i h (by omega))

theorem Paper.locked (a : Paper n R x y) (lock : Locked x n R w routes)
    (b : ∀i∈w.cs,bud w i<physical n) : Locked y n R w routes :=
  lock.transfer b (fun i l h => a.ip i (by unfold handle at l;unfold table;omega) h)
    (fun i l h => a.book i l (by unfold depot at h;omega))

theorem unchanged (a : Accounted x y u.n R e) (pos : 0<u.n) (wide : 128≤header t) :
    Protected t u R x y ∧ (∀i, 128≤i→i<R+296*physical u.n→y.index i=x.index i) ∧
      (∀i, i<R+296*physical u.n→y.value i=x.value i) := by
  have s := PortGauge.Trim.Yard.Files.space pos a.short R
  have z:=s.nonzero
  have m:=s.upper
  have b:=(PortGauge.Trim.Yard.fence R pos).2.1
  have g:= PortGauge.Trim.Yard.gap R pos
  have h := Nat.le_mul_of_pos_right (physical u.n) (by omega : 0<physical u.n)
  unfold endBox at b
  refine ⟨⟨?_,fun i _=>congrFun a.field i,fun i _ _=>a.val _ (by omega),a.res⟩,
    fun i _ _=>a.ix i (by omega) (by omega) (by omega),fun i _=>a.val _ (by omega)⟩
  intro i l _ outer
  exact a.ix i (by omega) (by omega) (by omega)

theorem Stock.adapt (st : Stock t D R s x r c) (same : b.line=c.line)
    (eq : b.purse=c.purse) : Stock t D R s x r b := by
  obtain ⟨⟨r₀,h₀,a,l⟩,loc,i,j,p,sl⟩ := st
  refine ⟨⟨r₀,h₀,?_,?_⟩,loc,i,j,?_,?_⟩
  · rw [same,eq];exact a
  · rw [eq];exact l
  · change Ready _ _ _ _ _ _ _ b.line.desk _ _ _
    rw [same,eq];exact p
  · rw [eq];exact sl

theorem Stock.move (st : Stock t D R s x r c) (fr : Parked D.u.n R x y)
    (h : State t D.u R d S v s y r q xs archive D.sc A rs E c.line c.purse z₀) :
    Stock t D R s y r c := by
  obtain ⟨⟨r₀,h₀,a,l⟩,loc,i,j,p,sl⟩ := st
  have q := Paper.parked fr D.positive
  have b := fun i hi => h.shape.panel.bound _ (PortGrowth.donor h.circuit.phase.base.escrow.layout (i:=i) hi)
  exact ⟨⟨_,_,a,q.locked l b⟩,q.locator loc,i,j,p.parked fr h.shape.panel
    h.circuit.prepared.resident.buffer h.circuit.tags,sl⟩

#print axioms Paper.trans
#print axioms Paper.parked
#print axioms Paper.paid
#print axioms Paper.locator
#print axioms Paper.locked
#print axioms unchanged
#print axioms Stock.adapt
#print axioms Stock.move

end PortArchiveRoute

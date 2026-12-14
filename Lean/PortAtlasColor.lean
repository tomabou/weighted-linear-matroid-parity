import PortAtlasScreen
/-! The branch condition is the actual stored receiver code of the
first real PP (or, if absent, PI), not an external decision. -/
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}
open PortRole (Plan Rebuilt rebuild task)
open PortLaunch.Records (ptr Item)
open PortSeedPair (floor plant pad)
open PortScanTariff (packet)
open PortCold (Sealed)
variable {a : Desk F P} {prior : Request t price D x}
open PortLaneProofBill (orient)
open PortClockShift (snapshot snapshotRun pair)
variable {e : Nat×Nat} {v w : Ctrl F P}
open ParityPrice (Lex half)
open PortRole (bank bits armAt)
open PortClockShift (code shifted halve atHalf sweepRun delta cache)
open PortAtlasShift (role)
variable {δ : Lex P}
open PortClip (Circuit Tags)
open ForestLine.Executable (Frontline)
open PortChart.Exit (Books)
open PortPulse (Archive)
open PortLedger (Record)
open BoardCalendar (Log)
open PortPivot (Bid)
open PortRoster (Roster)
variable {J : Type} {A : J→Nat→F} {rs : List J} {E xs : List Nat}
  {f : Frontline F P} {s : FiveStore.Store F} {d : Bid} {S : Labels}
  {r : Roster} {book : PortPrefix.Book F P} {rec : Record}
  {q₀ : Log F P} {ac : Archive} {w₀ : Books P} {sc : Scalars P}
open PortScanRecovered (labels roster)
open PortOrder (Order)
open PortLaunch (orderedR orderedC canonicalAxes)
open ParityGuard (Closed)
open PortZero (post)
open PortChart.Exit.Sweeper (Clear)
open PortClip (noted)
open BoardCalendar (Sample)
open PortOuterDebit (put)
variable {orig : Ctrl F P}
variable {c : Cycle F P}
open FiveScanOuter (Snapshot Chain Step)
open PortPrefix (Certified Extends size)
open PortLedger (UniqueIn)
open PortBill (lines)
open PortClip (Linked)
open PortFreshLog (Stock)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortZeroBill (note)
variable {boot : PortRosterBootPC.Ready t price D orig} {b : Cycle F P}
open PortOrder (Bridge Branch ReadFrame contact)
open PortClockShift (Stable)
variable {lft rgt : Nat}


structure Tagged (t : Table) (D : Job F P) (orig : Ctrl F P) (c : Cycle F P)
    (rec : Record) (x : Ctrl F P) (i j : Nat) : Prop extends Panel t D orig c rec x where
  raw : pair x=(i,j)
  one : x.index 37=1
  branch : Branch c.desk i j (x.index 36)
  high : x.index 97=orig.index 2+24*D.N

theorem Panel.read (h : Panel t D orig c rec x) (wide : 128≤header t)
    (fr : ReadFrame x y) (r : Actual t D orig c rec y) : Panel t D orig c rec y := by
  have a := h.plan
  have high := (PortRole.space a.arena wide).2.2
  refine ⟨r,⟨r.arena,r.prepared.loaded.space,(fr.same 1 (by decide) (by decide) (by decide)
    (by decide)).trans a.dim,r.prepared.resident.data,a.layout,?_,a.payload.small,?_⟩,
    (fr.protect wide D.u (orig.index 2)).signed h.actual.arena h.signed,h.order,h.oriented,
    h.matrix,h.bare,h.room⟩
  · intro k l
    exact (fr.same _ (by unfold bank;omega) (by unfold bank;omega) (by unfold bank;omega)
      (by unfold bank;omega)).trans (a.words k l)
  intro k l
  have atLeast := PortLaunch.Records.apart t D
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have low : 128≤ptr (base t D) k := by unfold base ptr;omega
  unfold Item
  rw [fr.same _ (by omega) (by omega) (by omega) (by omega),
    fr.same _ (by omega) (by omega) (by omega) (by omega),fr.val]
  exact a.payload.read k l

theorem Scanned.color (wide : 128≤header t) (h : Scanned t D orig c rec x)
    (f : post c.desk=some (lft,rgt)) :
    ∃ y,Runs D.sc D.u PortOrder.color x y (263*D.N+13) ∧ Tagged t D orig c rec y lft rgt := by
  have live := h.actual.session.armed.ready.live
  have lo := (PortRole.space h.actual.arena wide).2.2
  obtain ⟨_,right,kind⟩ := contact live f
  obtain ⟨_,base128,win,l,r⟩ := h.positions f
  obtain ⟨z,e,fr,eq,phase⟩ := h.actual.captured wide base128 win l r
  have read : z.index 107=rgt := congrArg Prod.snd eq
  have short := h.actual.prepared.loaded.stock.high rgt
    (by rw [h.actual.session.desk];exact right)
  obtain ⟨y,c₀,g,r36,r37⟩ := PortOrder.lookRun D.sc D.u
    ((fr.keep 1 (by decide)).trans h.plan.dim)
    ((fr.keep 97 (by decide)).trans h.high) lo (by rw [read];exact short)
  have keep := PortOrder.joinFrame fr g
  have a := (g.safe D.u.n (orig.index 2)).circuit wide phase
  refine ⟨y,(e.seq c₀).mono (by unfold physical Job.N;omega),h.toPanel.read wide keep a,
    g.pairEq.trans eq,r37,?_,(keep.same 97 (by decide) (by decide) (by decide) (by decide)).trans h.high⟩
  rw [r36,read,fr.keep _ (by unfold bank;omega),h.plan.words rgt right]
  exact kind

theorem Tagged.pp (h : Tagged t D orig c rec x i j) (m : test x (.le 36 37)) :
    c.desk.meet=some (i,j) := by
  change x.index 36≤x.index 37 at m
  rw [h.one] at m
  exact (h.branch.resolve_right (fun e=>by have := e.1;omega)).2

theorem Tagged.pi (h : Tagged t D orig c rec x i j) (m : ¬test x (.le 36 37)) :
    c.desk.meet=none ∧ c.desk.discover=some (i,j) := by
  change ¬x.index 36≤x.index 37 at m
  rw [h.one] at m
  exact (h.branch.resolve_left (fun e=>by have := e.1;omega)).2

#print axioms Scanned.color
#print axioms Tagged.pi
end PortAtlas

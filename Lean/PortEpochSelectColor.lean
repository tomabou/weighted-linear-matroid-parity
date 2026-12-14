import PortEpochSelectScreen
/-! The two labels are loaded from the physical pointer pair. Right role
decides whether to execute PP or PI. -/

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PeelArray (Block)
open PortScanTariff (packet)
open PortZero
open PortStrips
open PortRefresh (Plan Prices Filled)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open ParityGuard (Role covered)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R p X Y d₀ : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}


open PortScanArena (Arena Protected mark)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt rootCell)
open PortChart.Exit (Books)
open PortArm.Donor (Tagged)
open PortRefresh (queue heap)
open PortDeadlineMerge (key)
variable {num past : Nat→Nat} {w : Books P}

open PortOrder (contact Branch)
open PortClockShift (Stable)
open PortClip (capture)


theorem colorChoice (g : Awake t sc u V x) (m : Scanned t u g.R z g.r g.d)
    (wide : 128≤header t) (choice : post g.d=some (i,j)) :
    ∃ y,Runs sc u (color t) z y (410*physical u.n+53) ∧
      Frame t u g.R z y ∧ Branch g.X.line.desk i j (y.index 36) ∧
      y.index 37=1 ∧ PortClockShift.pair y=(i,j) := by
  have live:=(logical g).1
  have log : post g.X.line.desk=some (i,j):=(samePost g.view live).symm.trans choice
  obtain ⟨left,right,kind⟩ := PortOrder.contact live log
  rw [←g.view.shelf] at left right
  have geo := m.panel.geo wide
  have win:=(m.testHit choice).2
  have e : (z.index 92,z.index 42)=(ptr (queueBase t u) i,ptr (queueBase t u) j) := by
    unfold PortZero.answer PortZero.pair at win
    split at win
    · contradiction
    exact Option.some.inj win
  have a : z.index 92=ptr (queueBase t u) i := congrArg Prod.fst e
  have b : z.index 42=ptr (queueBase t u) j := congrArg Prod.snd e
  obtain ⟨b₀,k,held,raw⟩ := PortClip.captureRun sc u (x:=z)
    (by rw [a];unfold ptr;omega) (by rw [b];unfold ptr;omega)
  have eq : PortClockShift.pair b₀=(i,j):=by rw [raw,a,b,m.ids _ left,m.ids _ right]
  have keep : Frame t u g.R z b₀ := Frame.fixed wide geo.2.2.2
    (fun _ d=>held.keep _ (by omega)) held.val held.field held.res
  have res:=keep.plan m.panel wide
  obtain ⟨c,l,fr,arr⟩ := recoverRun sc res.space res.arena res.size
  have p : PortClockShift.pair c=(i,j) := by
    rw [PortClockShift.pair,fr.keep 106 (by decide),fr.keep 107 (by decide)];exact eq
  have h : c.index 107=j := congrArg Prod.snd p
  obtain ⟨y,n,mask,a36,a37⟩ := PortOrder.lookRun sc u
    ((fr.keep 1 (by decide)).trans res.size) arr geo.2.2.2 (by rw [h];exact m.panel.bound _ right)
  have sama (i : Nat) (hz : i<10 ∨ 128≤i) : y.index i=z.index i :=
    (mask.keep i (by omega) (by omega) (by omega)).trans
      ((fr.keep i (by omega)).trans (held.keep i (by omega)))
  have val := mask.val.trans (fr.val.trans held.val)
  refine ⟨y,((k.seq l).seq n).mono (by omega),Frame.fixed wide geo.2.2.2 sama val
    (mask.field.trans (fr.field.trans held.field)) (mask.res.trans (fr.res.trans held.res)),?_,
    a37,mask.pairEq.trans p⟩
  rw [a36,h,fr.keep _ (by unfold bank;omega),held.keep _ (by unfold bank;omega),
    m.panel.words j right,g.view.roles]
  exact kind

#print axioms colorChoice
end PortEpoch.Later.Selection

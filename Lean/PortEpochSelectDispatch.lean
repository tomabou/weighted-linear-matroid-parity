import PortEpochSelectRoute
/-! Every noninitial signed survey splits at a mechanically computed site.
The same actual branch executes across aliases and later compressed cuts. -/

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

open PortController (step program join)
open PortSplitPC (chunk)
variable {full start p₀ : Program} {quiet pi pp cross lag : Nat} {c : Cmd} {d₁:Check}

theorem Site.run (s : Site t full start quiet pi pp cross)
    (g : Awake t sc u V x) (wide:128≤header t) (pc:x.pc=addr start) :
    ∃y j, Segment (step full sc u) x y j ∧ j≤fee t u.n ∧ Frame t u g.R x y ∧
      Route g.X.line.desk quiet pi pp cross y := by
  obtain ⟨z,r,f,d,a,b⟩:=headRun g wide
  have one : test z (.le 25 10) ↔ z.index 25=0:=by rw [test,a];omega
  let m:=addr (middle t start quiet)
  let l:=addr (ending t start quiet pi)
  let w:=jump z m
  have two : test w (.le 25 11) ↔ z.index 25≤1:=by change z.index 25≤z.index 11 ↔ _;rw [b]
  have known : z.index 25≠0 →
      ∃j,Segment (step full sc u) x w j ∧ j≤330*physical u.n*packet t u.n+2+2:=
    fun no=>splitAt s.first r pc m (fun t=>False.elim (no (one.mp t))) (fun _=>rfl)
  cases d with
  | quiet none silent mode =>
    obtain ⟨j,seg,h⟩:=splitAt s.first r pc quiet (fun _=>rfl)
      (fun q=>False.elim (q (one.mpr mode)))
    exact ⟨_,j,seg,by unfold fee;omega,f.relocated _,.closed none silent rfl⟩
  | pi miss hit pair mode =>
    obtain ⟨j,seg,h⟩:=known (by omega)
    obtain ⟨k,next,cap⟩:=splitAt s.second (Runs.skip sc u w) (by rfl) pi
      (fun _=>rfl) (fun n=>False.elim (n (two.mpr (by omega))))
    exact ⟨_,_,join seg next,by unfold fee;omega,f.relocated pi,.rise miss hit pair rfl⟩
  | @pp i j hit pair mode =>
    obtain ⟨j₀,seg,h⟩:=known (by omega)
    obtain ⟨k,next,cap⟩:=splitAt s.second (Runs.skip sc u w) (by rfl) l
      (fun q=>False.elim (show False from by have :=two.mp q;omega)) (fun _=>rfl)
    let y:=jump w l
    have fy:Frame t u g.R x y:=f.relocated l
    let u₀:=resume g wide fy
    obtain ⟨v,tail,h₁,out,eq⟩:=tailRun u₀ wide pair hit
    by_cases same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j
    · obtain ⟨d,done,cap'⟩:=splitAt s.third tail (by rfl) pp
        (fun q=>False.elim ((eq.mp q) same)) (fun _=>rfl)
      exact ⟨_,_,join (join seg next) done,by unfold fee;omega,(fy.join h₁).relocated _,
        .joinAt hit out same rfl⟩
    obtain ⟨d,done,cap'⟩:=splitAt s.third tail (by rfl) cross
      (fun _=>rfl) (fun q=>False.elim (q (eq.mpr same)))
    exact ⟨_,_,join (join seg next) done,by unfold fee;omega,(fy.join h₁).relocated _,
      .augment hit out same rfl⟩

#print axioms Site.run
end PortEpoch.Later.Selection

import PortEpochCensusRun
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Split rank-free zero detector and compact restart in one fixed continuation. -/
namespace PortEpoch.Census
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortBill (physical cost ceiling resetLimit)
open PortPrefix (Certified Extends Book spent diff size tab)

open PortTracked (body front back)
open PortController (step join)
open PortResidual (period tariff monotone)
open PortDispatchLedger (kernel)

open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveBound (width)
open StencilPort (header)
open PortGauge.Trim (dualSupplement squareFee passFee)

set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {K fuel deg n extra reject ret : Nat} {a : Recipe .rect (2*K) (4*K+1)}

open PhaseMachine (Bill)
open PortBill (invoice visits)
open PortPrefix (sum_more resets_more)
open FiveStoreBudget (adds)
open FiveScanCost (total)
open FiveIndexCost (paths)
open ParityPrice (Lex)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {v w : Book F P} {m : Nat}
  {D : Job F P} {x y z : Ctrl F P} {price : Cmd} {middle right gap tail : Program}
  {cross C : Nat}

open PortGauge.Trim (Shadow)
open PortGauge.Trim.Yard (allocate)
open PortGauge.Trim.Yard.Ink (Site Dossier)
open PortGauge.Reroll (control)
open PortChart.Exit (Harvest)
open PortBill (lines)
open PortScanArena (Arena)
open PortWalkPath (Prepared)
open PortCopyWalk (finalBook)
open PortTrace (Schedule)
open FiveStore (Store eval)
open PortPivot (Bid)
open PortRoster (Roster)
open PortStrips (linked Found)
open PortAtlas (Cycle)
open BoardCalendar (Log)
open ParityDefect (defect)
variable {h : Harvest F P} {d : Bid} {s : Store F} {r : Roster}
  {q : Log F P} {pool xs : List Nat} {R resume i j : Nat} {copy : Bool} {onset more : Program}
  {routes : Nat→List Nat} {b : Cycle F P}

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}

open PortController (program)
open PortSplitPC (chunk)
variable {p full : Program} {yes no : Nat}

def branch (t : Table) (p : Program) (yes no : Nat) :=
  p ++ chunk (addr p) (census t) (.le 10 12) yes no

def Switch (t : Table) (full p : Program) (yes no : Nat) :=
  ∃ rest, full=branch t p yes no ++ rest

theorem switchPlaced (h : MarkedLayout a price reject ret middle gap tail copy resume
    (branch a.tab p yes no) more) :
    Switch a.tab (body a price reject ret middle gap tail) p yes no := by
  obtain ⟨rest,eq⟩ := PortGauge.Trim.Yard.Ink.Marked.installed h.site
  change ∃ z, PortDispatchLedger.body a ret _ _ = branch a.tab p yes no ++ z
  rw [eq]
  simp only [PortReplayAt.place,List.append_assoc]
  exact ⟨_,rfl⟩

theorem Switch.run (l : Switch t full p yes no)
    (h : Runs sc u (census t) x y j) (pc : x.pc=addr p)
    (target : Nat) (yt : test y (.le 10 12)→target=yes)
    (nt : ¬test y (.le 10 12)→target=no) :
    ∃ i, Segment (step full sc u) x (jump y target) i ∧ i≤j+2 := by
  obtain ⟨rest,rfl⟩ := l
  let d : Check := .le 10 12
  let c := census t
  let f := program p
  have len : f.length=addr p := by unfold f;rw [progEq,List.length_append];rfl
  have eq : program (branch t p yes no ++ rest)=
      f ++ c.emit (addr p) ++ d.op yes::Inst.jump no::rest := by
    unfold f
    rw [progEq,progEq p]
    simp only [branch,chunk,d,c,List.append_assoc,List.cons_append,List.nil_append]
  obtain ⟨i,lim,e⟩ := h f (d.op yes::Inst.jump no::rest)
  rw [len,show jump x (addr p)=x from by rw [←pc];rfl] at e
  let g := f ++ c.emit (addr p)
  have endAt : g.length=addr p+c.size := by
    unfold g
    rw [List.length_append,len,Cmd.length]
  classical
  by_cases b : test y d
  · have pt := branchT sc u b g (Inst.jump no::rest) yes
    rw [endAt] at pt
    exact ⟨_,by rw [step,eq,yt b];exact join e (.go pt (.stay _)),by omega⟩
  have pt := branchF sc u b g (Inst.jump no::rest) yes
  have z := jumpTo sc u y (g++[d.op yes]) rest no
  rw [List.length_append,List.length_singleton,List.append_assoc,List.cons_append,List.nil_append] at z
  rw [endAt] at pt z
  exact ⟨_,by rw [step,eq,nt b];exact join e (.go pt (.go z (.stay _))),by omega⟩

def Site2 (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (copy : Bool) (p more : Program) (no : Nat) :=
  MarkedLayout a price reject ret middle gap tail copy (addr p)
    (branch a.tab p (endPC a price reject ret middle gap) no) more

theorem site2 (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap start : Program) (copy : Bool) (more : Program) (no : Nat) :
    ∃ tail, Site2 a price reject ret middle gap tail copy
      (PortPeelSite.pre a ret (front a price reject middle) gap start) more no := by
  let p := PortPeelSite.pre a ret (front a price reject middle) gap start
  let suffix₀ := chunk (addr p) (census a.tab) (.le 10 12)
    (endPC a price reject ret middle gap) no
  have place : PortPeelSite.pre a ret (front a price reject middle) gap (start++suffix₀)=
      branch a.tab p (endPC a price reject ret middle gap) no := by
    simp only [PortPeelSite.pre,commit,p,suffix₀,branch,List.append_assoc]
  obtain ⟨tail,m⟩ := markedLayout a price reject ret middle gap (start++suffix₀) copy (addr p) more
  rw [place] at m
  exact ⟨tail,m⟩


def gate (t : Table) (p : Program) (r : Nat) := PortReplayAt.place (setup t) p r

def Together (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (copy : Bool) (p more : Program) (r : Nat) :=
  Site2 a price reject ret middle gap tail copy (gate a.tab p r) more (addr p)

theorem joint (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap start : Program) (copy : Bool) (more : Program) (r : Nat) :
    ∃ tail, Together a price reject ret middle gap tail copy
      (PortPeelSite.pre a ret (front a price reject middle) gap start) more r := by
  let p := PortPeelSite.pre a ret (front a price reject middle) gap start
  let suffix₀:=(setup a.tab).emit (addr p)++[Inst.jump r]
  have place:PortPeelSite.pre a ret (front a price reject middle) gap (start++suffix₀)=
      gate a.tab p r:=by
    simp only [PortPeelSite.pre,commit,p,suffix₀,gate,PortReplayAt.place,List.append_assoc]
  obtain ⟨tail,m⟩:=site2 a price reject ret middle gap (start++suffix₀) copy more (addr p)
  rw [place] at m
  exact ⟨tail,m⟩

theorem Together.ready {r : Nat}
    (m : Together a price reject ret middle gap tail copy p more r) :
    PortReplayAt.Installed (body a price reject ret middle gap tail) (setup a.tab) p r := by
  obtain ⟨rest,eq⟩:=switchPlaced m
  unfold PortReplayAt.Installed
  rw [eq]
  simp only [branch,gate,List.append_assoc]
  exact ⟨_,rfl⟩

#print axioms Switch.run
#print axioms joint
#print axioms Together.ready
end PortEpoch.Census


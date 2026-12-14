import PortScrubPlay

/-! Fixed full press-and-scrub installed in the existing program.
The only premises are state, accounting invariants and placement;
neither a sweep player nor a state-relocation premise remains. -/
namespace PortCue
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable
open PortChart (Cmd Runs)
open PortChart.Exit (Books Station)
open PortChart.Exit.Sweeper hiding run
open PortChart.Exit.Sweeper.Driver (price)
open PortClip (Circuit Encounter pending noted released issued action)
open PortBill (physical lines cost)
open PortPrefix (Book Certified Extends diff spent size)
open PortPulse (Archive)
open PortPulseRetire (retired)
open PortTracked (front back)
open PortNativePC (beginAt)
open PortPivot (Bid)
open PortRoster (Roster)
open PortChart (Labels)
open RollKernel (Recipe)
open StencilPort (header)
open TensorBlocks (Table)
open BoardCalendar (Log History)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 7200

variable {F P L : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {t : Table} {f : Frontline F P} {w : Books P}
  {s : FiveStore.Store F} {v : Book F P} {archive : Archive} {q : Log F P}
  {A : L→Nat→F} {rs : List L} {E stock : List Nat} {r : PortRoster.Roster} {d : Bid} {S : Labels}
  {K i j R c deg : Nat} {x : Ctrl F P}

theorem fuseClearedPC (a : Recipe .rect (2*K) (4*K+1)) (seed : Cmd)
    (reject ret done : Nat) (left right gap tail : Program)
    (start : Encounter a.tab u R d S v s x r q stock archive sc A rs E f w i j)
    (ready : Invoiced u v (pending u archive))
    (owns : ActiveClaims f.desk f.mark (v.log.edits.foldl FiveStoreLayout.record FiveStoreLayout.empty))
    (wide : 128≤header a.tab) (old : PortRole.Words u.n R x f.desk)
    (pc : x.pc=beginAt a seed left) (hc : minimum a≤c) (deg : Nat) :
    let program := nativeSite a seed left done right (PortScrub.cmd a.tab)
    ∃ k ys o pre b mid γ out,
      let new := sweptBook u (f.fuseAt i j (2*k) (2*k+1)) (retired (PortClip.append v o b) (released u f i j) γ)
      stock=k::ys ∧ FiveStoreBudget.tick (FiveBound.width u.n) s o=some (pre,b) ∧
      Evict.Trace (FiveBound.width u.n) pre (released u f i j) mid γ ∧
      size v<size new ∧ PortNative.Step a ret (front a seed reject program)
        (back a seed reject ret program gap tail) sc u c deg v new
        (diff (spent u.n new) (spent u.n v)) x
        (fun y=>y.pc=done ∧ SweepReturn a.tab u R d S new out y (PortClip.painted q f i j k r) q ys
          (PortPulse.renameAt (lines u.m u.n) archive f.desk (f.desk.indexedFork i j))
          sc A rs E (sweep (f.fuseAt i j (2*k) (2*k+1))) (w.fuse f i j (2*k) (2*k+1))) := by
  exact fuseSweepPC a seed (PortScrub.cmd a.tab) reject ret done left right gap tail start ready
    owns PortScrub.play PortScrub.relocate wide old pc hc deg

#print axioms fuseClearedPC

end PortCue

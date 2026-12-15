import WordGrowQuietLane
import WordClockRestartSetup
import WordBootBoardAt
import WordBiasBounds

namespace WordAudit.Clock.Agenda.Send.High.Grid
open Lean.Grind WordRAM Ordinary Native ParityCode PortChart.Exit.RoundState.Rotor
open WordAudit.Sweep
open FieldCPU.Gift.Restore (highWidth)
open RollKernel (Recipe)
open PortBill (physical)
open StencilStartup (directory)
open StencilPort (header)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000

variable {k f b K rate W pc:Nat} {a:Recipe .rect (2*k) (4*k+1)} {g:Design}
  {marked:Nat→Nat→List Code} {prog:List Code}
  {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : ParityCode.Input F P} {sc : Scalars P} {C:Codec F f} {weights:Ix b→Word b}

def stationed (a:Recipe .rect (2*k) (4*k+1)) (g:Design) (marked:Nat→Nat→List Code):Design :=
  prepare a g (Seed.sectionAt a.tab) (Bind.mountedAt a.tab) (quietPost marked)

theorem fixedBranch (a:Recipe .rect (2*k) (4*k+1)) (g:Design)
    (fixed:∀p pc,(marked p pc).length=(marked p 0).length):
    fixedPost a g (Seed.sectionAt a.tab) (Bind.mountedAt a.tab) (quietPost marked):=
  quietPostLen fixed _ _

theorem Marked.installed
    (fixed:∀p pc,(marked p pc).length=(marked p 0).length)
    (image:prog=binary a (stationed a g marked))
    (entry:pc=loopHead a (stationed a g marked))
    (legal:u.Legal) (even:u.m%2=0) (big:4≤u.m)
    (input:WordSize.Axis.Integers sc u W) (main:WordSize.maxPrice u W≤K)
    (space:Linear.RoomFor b 4 1 K (highWidth u) 1 1)
    (child:Marked a C weights prog sc u pc K rate marked):
    QuietOnly a C weights prog sc u pc K (premium a u.n rate)
      (directory a.tab u.n+physical u.n*physical u.n)
      (reserveAt a u) (serviceAt a u) (bankAt a u):=by
  obtain ⟨job,rfl,hdr,_⟩:=WordBootBoardAt.job a.tab sc legal even big
  let sweep:=Seed.sectionAt a.tab
  let schedule:=Bind.mountedAt a.tab
  let post:=quietPost marked
  let pos:=extraPc a g sweep schedule
  let init:=early a g sweep schedule post
  have e:pc=headPc a g sweep schedule post:=
    entry.trans (installedHead a g sweep schedule post (fixedBranch a g fixed))
  have start:=seedAt a g sweep schedule post
  have before:Seed.withSweep a g.ex (coldPC a g) g.halt init=init++sweep (sweepPc a g):=by
    unfold Seed.withSweep
    rw [start]
  have spot:pc=pos+(quietPost marked pos pc).length:=by
    rw [quietPostLen fixed]
    exact e
  obtain ⟨tail,layout⟩:=installedClock a g sweep schedule post
  rw [←e] at layout
  refine Marked.mounted (d:=g.d) (alt:=g.alt) (q:=routePC a (stationed a g marked))
    (dest:=(stationed a g marked).dest) (rise:=risePC a (stationed a g marked)) (back:=tail)
    child hdr start ?_ (meterNow a g sweep schedule post) rfl rfl spot ?_ input main space
  · rw [before];rfl
  · rw [before]
    exact image.trans layout

theorem Marked.quiet {pad d:Nat}
    (fixed:∀p pc,(marked p pc).length=(marked p 0).length)
    (image:prog=binary a (stationed a g marked))
    (entry:pc=loopHead a (stationed a g marked))
    (legal:u.Legal) (even:u.m%2=0) (big:4≤u.m)
    (input:WordSize.Axis.Integers sc u W) (bound:W≤(u.n+2)^d)
    (base:Small pad 5000) (lift:WordGlobalWidth.bits pad d u.n≤b)
    (child:Marked a C weights prog sc u pc (WordRenewRoom.cap u W) rate marked):
    QuietOnly a C weights prog sc u pc (WordRenewRoom.cap u W) (premium a u.n rate)
      (directory a.tab u.n+physical u.n*physical u.n)
      (reserveAt a u) (serviceAt a u) (bankAt a u):=by
  have receipt:=Origin.roomAt legal bound base
  exact Marked.installed fixed image entry legal even big input
    (by have:=receipt.2.2.2;omega) (WordGlobalWidth.room_up receipt.1 lift) child

#print axioms Marked.installed
#print axioms Marked.quiet
end WordAudit.Clock.Agenda.Send.High.Grid

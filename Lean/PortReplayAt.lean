import PortReplayBill

/-!
Put the label continuation immediately before the support solver. Its
absolute address is known before the loop is laid out: the cursor-done
branch jumps back to it, and a single literal jump exits the relabeler.
No solver length, field test, or input is used to settle this address.
-/
namespace PortReplayAt
open Lean.Grind PortBill PortPrefix
open PortChart (Cmd Runs addr progEq jumpTo)
open PortController (step program join)
open RollKernel (Recipe)
open ParityCode ParityRectRun

variable {k : Nat} {F P : Type} {x y : Ctrl F P}
    {resume j : Nat} {prefixCode rest full : Program} {cmd : Cmd}

def place (cmd : Cmd) (prefixCode : Program) (resume : Nat) :=
  prefixCode ++ cmd.emit (addr prefixCode) ++ [.jump resume]

def Installed (full : Program) (cmd : Cmd) (prefixCode : Program) (resume : Nat) :=
  ∃ rest, full = place cmd prefixCode resume ++ rest

theorem site (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (main gap onset : Program)
    (reject resume : Nat) (cmd : Cmd) (more : Program) :
    let anchor := PortPeelSite.pre a ret main gap onset
    let entry := place cmd anchor resume
    ∃ tail, PortPeelRoute.Site a ret main (PortRelease.back a ret main gap tail)
        reject (addr anchor) entry more ∧
      Installed (PortDispatchLedger.body a ret main (PortRelease.back a ret main gap tail))
        cmd anchor resume := by
  intro anchor entry
  let suffix := cmd.emit (addr anchor) ++ [Inst.jump resume]
  have eq : PortPeelSite.pre a ret main gap (onset++suffix) = entry := by
    simp only [entry,place,anchor,suffix,PortPeelSite.pre,PortChart.commit,List.append_assoc]
  obtain ⟨tail,pos⟩ := PortPeelSite.together a ret main gap (onset++suffix) reject
    (addr anchor) more
  rw [eq] at pos
  refine ⟨tail,pos,?_⟩
  rw [pos]
  unfold Installed
  simp only [PortPivotLoop.body,PortPivotProducer.body,PortPivotProducer.front,
    PortPivotGate.pre,PortPivotGate.screen,PortPivotGate.testAt,PortPivotGuard.extend,
    PortPivotGuard.test,PortDispatchLedger.body,PortStencilPortal.wrap,
    PortPeelLead.front,List.append_assoc]
  exact ⟨_,rfl⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {u : Input F P}

theorem invoke (installed : Installed full cmd prefixCode resume)
    (pc : x.pc=addr prefixCode) (r : Runs sc u cmd x y j) :
    ∃ l, Segment (step full sc u) x (jump y resume) l ∧ l≤1+j := by
  obtain ⟨rest,rfl⟩ := installed
  have atPC : (program prefixCode).length=addr prefixCode := by
    rw [progEq,List.length_append];rfl
  obtain ⟨n,cap,body⟩ := r (program prefixCode) (Inst.jump resume::rest)
  rw [atPC,show jump x (addr prefixCode)=x from by rw [←pc];rfl] at body
  let before := program prefixCode ++ cmd.emit (addr prefixCode)
  have length : before.length=addr prefixCode+cmd.size := by
    unfold before;rw [List.length_append,atPC,cmd.length]
  have e := jumpTo sc u y before rest resume
  rw [length] at e
  have last : Segment (code (before ++ Inst.jump resume::rest) sc u)
      (jump y (addr prefixCode+cmd.size)) (jump y resume) 1 := .go e (.stay _)
  refine ⟨_,?_,Nat.add_le_add_left cap 1⟩
  have eq : program (place cmd prefixCode resume ++ rest)=
      program prefixCode ++ cmd.emit (addr prefixCode) ++ Inst.jump resume::rest := by
    rw [progEq,progEq prefixCode]
    simp only [place,List.append_assoc,List.cons_append,List.nil_append]
  rw [step,eq]
  exact join body last

#print axioms site
#print axioms invoke
end PortReplayAt

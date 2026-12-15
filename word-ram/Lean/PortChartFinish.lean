import PortChartTerminal

/-! A concrete terminal proof for the normalized chart and its current even-endpoint tags suffices to execute through the *original* PC22 scanner, including rejection whenever a penalty was selected. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
open ParitySquare (Walk)
variable {t : Table} {d : Bid} {B : List Nat}

/-- A launch line cannot be emitted. The only negative branch is an auxiliary penalty. -/
def Branches (u : Input F P) (B : List Nat) (o : Answer) : Prop :=
  (o=none ∧ ∃ e∈chosen u B, e∈extra u) ∨
  (o=some (chosen u B) ∧ ∀ e∈chosen u B,e∈u.G)

omit [IntModule P] [LE P] [DecidableLE P] in
theorem branchResult (f : Nat → F) (h : selected u f=chosen u B) :
    Branches u B (answer u f (u.m/2)) := by
  unfold Branches answer
  rw [←h]
  by_cases p : checked f u.g (u.m/2)=true
  · rw [ite_eq_left p,onlyOriginal f p]
    exact .inr ⟨rfl,fun _ he=>(List.mem_filter.mp he).1⟩
  · rw [ite_eq_right p]
    left
    refine ⟨rfl,Classical.byContradiction ?_⟩
    intro bad
    exact p (noPenalty _ (fun e he hx=>bad ⟨e,he,hx⟩))

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem terminalRun (t : Table) (before after : Program) (sc : Scalars P)
    (l : u.Legal) (even : u.m%2=0) (p : Manifest t u d x)
    (dim : x.index (StencilPort.header t)=64*u.n) (empty : x.result=[])
    (pc : x.pc=addr before) (h : Tagged t u B x)
    {J : Type} (z : TerminalOddCertificate.Proof (normalized u) u.rows (ordinary u ++ units u)
      (tagged sc u) (chosen u B) J) :
    ∃ j o, Walk (PortController.step (commit t before after) sc u) x j o ∧
      j≤4012*u.n ∧ u.right o ∧ Branches u B o := by
  obtain ⟨y,j,r,b,shape,g⟩ := commitRun t before after sc l p dim empty pc h
  obtain ⟨k,q,w⟩ := PortController.scans (commit t before after) sc (u:=u) (x:=y)
    _ shape.pc shape.count shape.zero shape.width shape.empty
  have proof : TerminalOddCertificate.Proof (normalized u) u.rows (ordinary u ++ units u)
      (tagged sc u) (selected u y.field) J := by rw [g];exact z
  refine ⟨_,_,chain r w,?_,chooseProof sc even proof,branchResult _ g⟩
  have m := l.1
  have n := l.2.1
  unfold Input.n at n b ⊢
  omega

end PortChart

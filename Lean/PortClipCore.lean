import PortClipNormal
import PortClipProducer
import PortScanArena
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A guarded rank edit in the same WHILE language as the active
roster. The register tag and *both* rank vectors come from the actual
masked pass. The same dispatcher rotates at the measured threshold. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open ForestLine.Executable (Shelf Clip)
open PortRosterFuse (Staged)
set_option maxHeartbeats 1450000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {ys : List Nat} {w : Key} {c : Clip} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

open StencilClipBuild (factor finish secondFee)
open StencilPivotBuild (probe firstFee)

def oriented (a : Recipe .rect (2*l) (4*l+1)) (rev : Bool) :=
  lift (probe a.tab) ;;ₚ fork (.zero (.reg 1)) skip
    (lift (finish a.tab rev) ;;ₚ lift (PortDispatch.cmd a))

def amount (a : Recipe .rect (2*l) (4*l+1)) (n j : Nat) :=
  factor a.tab*(physical n*width n)+StencilEdit.fee a (physical n) (width n) j+19

structure Inputs (u : Input F P) (c : Clip) (w : Key) (x : Ctrl F P) : Prop where
  ready : StencilClipPair.Ready (physical u.n) c.inside (tape x)
  donor : x.index 22=w.donor
  gate : x.index 23=w.gate
  row : x.index 28=w.row
  col : x.index 29=w.col

abbrev Live (t : Table) (u : Input F P) (s : Store F) (x : Ctrl F P) :=
  StencilRelink.Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape x)

structure Returned (t : Table) (u : Input F P) (s : Store F) (x y : Ctrl F P) : Prop where
  buffer : Live t u s y
  frame : StencilRelink.Frame t (physical u.n) (directory t u.n) (tape x) (tape y)
  value : y.value=x.value
  result : y.result=x.result

def Valid (n : Nat) (s : Store F) (w : Key) :=
  w.donor<physical n ∧ w.gate<physical n ∧ eval s w.donor w.gate≠0

theorem perform (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P)
    (b : Live a.tab u s x) (inp : Inputs u c w x) (h : Valid u.n s w) :
    ∃ y s₂ j, Runs sc u (oriented a w.rev) x y (amount a u.n j) ∧
      FiveStoreBudget.tick (width u.n) s (edit (eval s) c w)=some (s₂,j) ∧
      Returned a.tab u s₂ x y := by
  have l : (tape x).ix 22=w.donor := inp.donor
  have r : (tape x).ix 23=w.gate := inp.gate
  have t : (tape x).ix 28=w.row := inp.row
  have z : (tape x).ix 29=w.col := inp.col
  have cap := PortDispatch.capacity u.n
  have hl : (tape x).ix 22<physical u.n := by rw [l];exact h.1
  have hr : (tape x).ix 23<physical u.n := by rw [r];exact h.2.1
  obtain ⟨m,p,f,g⟩ := StencilPivotBuild.lookup b cap hl hr
  have nz : m.mem 1≠0 := by rw [g,l,r];exact h.2.2
  obtain ⟨v,q,k⟩ := StencilClipBuild.next w.rev inp.ready b cap hl hr f g nz
  rw [l,r,t,z] at k
  obtain ⟨y,s₂,j,act,e,u',j'⟩ := PortDispatch.rank a u.n k.buffer k.args k.tag
  let m' := pack x m x.pc
  let v' := pack m' v m'.pc
  have ok : ¬test m' (.zero (.reg 1)) := nz
  have prep := liftRun sc u p
  have next : Runs sc u (lift (finish a.tab w.rev)) m' v' (secondFee a.tab (physical u.n) (width u.n)) :=
    liftRun sc u (x:=m') q
  have done := liftRun sc u (x:=v') e
  have bound := StencilClipBuild.charged a.tab
    (Nat.lt_of_lt_of_le b.live.positive b.live.narrow) b.live.positive
  exact ⟨_,s₂,j,(prep.seq (Runs.no ok (next.seq done) skip)).mono
    (by unfold amount;omega),act,u',k.frame.trans j',rfl,rfl⟩

#print axioms perform
end PortClip

import PortChartGaugeBuild
import PortClipCore

/-! Runtime orientation selection and guarded reciprocal. The inverse,
all factors, and the rank-tag dispatch are actual compiled operations. -/
namespace PortGauge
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
open PortClip (Live Returned)
open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilGaugePair (left right)
set_option maxHeartbeats 1450000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

open StencilGaugeBuild (factor finish secondFee)
open StencilPivotBuild (probe firstFee)

def oriented (a : Recipe .rect (2*l) (4*l+1)) (rev : Bool) :=
  lift (probe a.tab) ;;ₚ fork (.zero (.reg 1)) skip
    (lift (finish a.tab rev) ;;ₚ lift (PortDispatch.cmd a))

def amount (a : Recipe .rect (2*l) (4*l+1)) (n j : Nat) :=
  factor a.tab*(physical n*width n)+StencilEdit.fee a (physical n) (width n) j+19

def cmd (a : Recipe .rect (2*l) (4*l+1)) :=
  fork (.le 28 29) (oriented a false) (oriented a true)

def edit (A : Nat→Nat→F) (H : Nat→Bool) (rev : Bool) (d r : Nat) : FiveStore.Op F :=
  .rank (left A H rev d r) (right A H rev d r)

structure Inputs (u : Input F P) (H : Nat→Bool) (rev : Bool) (d r : Nat) (x : Ctrl F P) : Prop where
  ready : Bits (tape x) (physical u.n) (flags H rev)
  donor : x.index 22=d
  gate : x.index 23=r
  side : x.index 28=rev.toNat
  zero : x.index 29=0

def Valid (n : Nat) (s : Store F) (d r : Nat) :=
  d<physical n ∧ r<physical n ∧ eval s d r≠0

theorem perform (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P)
    (b : Live a.tab u s x) (inp : Inputs u H rev d r x) (h : Valid u.n s d r) :
    ∃ y s₂ j, Runs sc u (oriented a rev) x y (amount a u.n j) ∧
      FiveStoreBudget.tick (width u.n) s (edit (eval s) H rev d r)=some (s₂,j) ∧
      Returned a.tab u s₂ x y := by
  have l : (tape x).ix 22=d := inp.donor
  have ri : (tape x).ix 23=r := inp.gate
  have cap := PortDispatch.capacity u.n
  have hl : (tape x).ix 22<physical u.n := by rw [l];exact h.1
  have hr : (tape x).ix 23<physical u.n := by rw [ri];exact h.2.1
  obtain ⟨m,p,f,g⟩ := StencilPivotBuild.lookup b cap hl hr
  have nz : m.mem 1≠0 := by rw [g,l,ri];exact h.2.2
  obtain ⟨v,q,k⟩ := StencilGaugeBuild.next rev inp.ready b cap hl hr f g nz
  rw [l,ri] at k
  obtain ⟨y,s₂,j,act,e,u',j'⟩ := PortDispatch.rank a u.n k.buffer k.args k.tag
  let m' := pack x m x.pc
  let v' := pack m' v m'.pc
  have ok : ¬test m' (.zero (.reg 1)) := nz
  have prep := liftRun sc u p
  have next : Runs sc u (lift (finish a.tab rev)) m' v' (secondFee a.tab (physical u.n) (width u.n)) :=
    liftRun sc u (x:=m') q
  have done := liftRun sc u (x:=v') e
  have bound := StencilGaugeBuild.charged a.tab
    (Nat.lt_of_lt_of_le b.live.positive b.live.narrow) b.live.positive
  exact ⟨_,s₂,j,(prep.seq (Runs.no ok (next.seq done) skip)).mono
    (by unfold amount;omega),act,u',k.frame.trans j',rfl,rfl⟩

theorem run (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P)
    (b : Live a.tab u s x) (inp : Inputs u H rev d r x) (h : Valid u.n s d r) :
    ∃ y s₂ j, Runs sc u (cmd a) x y (amount a u.n j+2) ∧
      FiveStoreBudget.tick (width u.n) s (edit (eval s) H rev d r)=some (s₂,j) ∧
      Returned a.tab u s₂ x y := by
  obtain ⟨z,b',j,op,tick,after⟩ := perform a sc b inp h
  refine ⟨z,b',j,?_,tick,after⟩
  cases rev
  · have side : test x (.le 28 29) := by
      change x.index 28 ≤ x.index 29
      rw [inp.side,inp.zero];decide
    exact (Runs.yes side op (oriented a true)).mono (by omega)
  have side : ¬test x (.le 28 29) := by
    change ¬x.index 28 ≤ x.index 29
    rw [inp.side,inp.zero];decide
  exact (Runs.no side op (oriented a false)).mono (by omega)

#print axioms perform
#print axioms run
end PortGauge


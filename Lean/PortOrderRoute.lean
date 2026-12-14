import PortOrderTagged
import PortOrderPanel
import PortSplitPC
/-! Two actual checked register branches, one immutable instruction list:
an empty detector immediately resumes the strict clock; otherwise both
raw ids are read and the role determines which mutation site is reached. -/
namespace PortOrderRoute
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical install
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortBill (physical)
open ParityPrice (Lex)
open PortDiscoveryWake (Lit front land motion)
open PortPrimePC (Landed fee rest)
open PortPrimeTarget (threshold)
open PortPrimePanel (landAt prefixAt place)
open PortZeroBill (log)
open PortNative (Interior)
open PortOrder (probe detect Observed)
open PortChart.PriceBank (program)
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k K i j : Nat} {δ : Lex P}

open PortOrder (Tagged color colorRun)
open PortRole (afterDesk)
open PortZero (post)
open PortSplitPC (chunk segment install)
open PortNativePC (beginAt)
open PortScanBoot (middle)


def Routed (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P)
    (y : Ctrl F P) (i j : Nat) (trees : Trees) (quiet pp pi : Nat) : Prop :=
  (Observed prior δ y i j trees ∧ post (afterDesk prior δ i j)=none ∧ y.pc=quiet) ∨
  ∃ v, ∃ h : Observed prior δ v i j trees, ∃ l r,Tagged h y l r ∧
    ((y.pc=pp ∧ (afterDesk prior δ i j).meet=some (l,r)) ∨
     (y.pc=pi ∧ (afterDesk prior δ i j).meet=none ∧ (afterDesk prior δ i j).discover=some (l,r)))

def testCode (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (left : Program) (quiet : Nat) :=
  chunk (beginAt a price left) skip (.le 92 1) quiet (beginAt a price left+2)

def tags (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (left : Program) (quiet pp pi : Nat) :=
  chunk (beginAt a price (left++testCode a price left quiet)) color (.le 36 37) pp pi

def code (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (left : Program) (quiet pp pi : Nat) :=
  testCode a price left quiet ++ tags a price left quiet pp pi

theorem stage (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (left : Program) (quiet : Nat) :
    beginAt a price left+2=beginAt a price (left++testCode a price left quiet) := by
  simp [beginAt,testCode,chunk,skip,Nat.add_assoc]

theorem run (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd)
    (reject ret quiet pp pi : Nat) (left right gap tail : Program)
    {prior : PortRosterBootPC.Ready a.tab price D z} (wide : 128≤header a.tab)
    (h : Observed prior δ x i j trees) (pc : x.pc=beginAt a price left) :
    ∃ y n, Segment (step (body a price reject ret
      (middle a price (left ++ code a price left quiet pp pi ++ right)) gap tail) D.sc D.u) x y n ∧
      n≤263*D.N+17 ∧ Routed prior δ y i j trees quiet pp pi := by
  let p := beginAt a price left+2
  let suffix := tags a price left quiet pp pi ++ right
  have clean := segment a price reject ret quiet p left suffix gap tail (.le 92 1)
    (Runs.skip D.sc D.u x) pc
  have arranged : install a price left skip (.le 92 1) quiet p suffix =
      middle a price (left ++ code a price left quiet pp pi ++ right) := by
    simp only [p,suffix,install,code,testCode,List.append_assoc]
  rw [arranged] at clean
  cases d : post (afterDesk prior δ i j) with
  | none =>
    obtain ⟨n,r,c⟩:=clean quiet (fun _=>rfl) (fun no=>False.elim (no (h.zero d)))
    exact ⟨_,n,r,by omega,.inl ⟨h.relocate quiet,d,rfl⟩⟩
  | some e =>
    obtain ⟨l,r⟩ := e
    have nz := (h.positions d).1
    obtain ⟨m,u,b⟩:=clean p (fun yes=>False.elim (nz yes)) (fun _=>rfl)
    obtain ⟨y,c,hue⟩:=colorRun wide (h.relocate p) d
    let dst := if (afterDesk prior δ i j).meet=none then pi else pp
    obtain ⟨n,t,jumpLim⟩ := segment a price reject ret pp pi
      (left++testCode a price left quiet) right gap tail (.le 36 37) c
      (stage a price left quiet) dst
      (fun w=>by simp [dst,hue.pp w]) (fun w=>by simp [dst,(hue.pi w).1])
    have finalAt : install a price (left++testCode a price left quiet) color (.le 36 37) pp pi right =
        middle a price (left ++ code a price left quiet pp pi ++ right) := by
      simp only [install,code,tags,List.append_assoc]
    rw [finalAt] at t
    refine ⟨_,_,join u t,by omega,.inr ⟨_,h.relocate p,l,r,hue.relocate dst,?_⟩⟩
    by_cases w : test y (.le 36 37)
    · exact .inl ⟨show dst=pp by simp [dst,hue.pp w],hue.pp w⟩
    exact .inr ⟨show dst=pi by simp [dst,(hue.pi w).1],hue.pi w⟩

#print axioms stage
#print axioms run
end PortOrderRoute

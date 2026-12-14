import PortZeroCold
import PortLaneColdPC

/-! Place the zero matcher and its branch after the actual cold launch.
Register 90 is made 1; test 1 ≤ sender_ptr jumps to the exact given
wake continuation, otherwise it falls through to the strict scanner. -/
namespace PortZeroPC
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortZero (axisDesk Hold Checked)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k : Nat}

def cmd (t : Table) := PortZero.cold t ;;ₚ block [.lit 90 1]
def site (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  cursor a price + (cmd a.tab).size + 1
def glue (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  PortNativePC.codeSite (cursor a price) (cmd a.tab) (site a price)
def dispatch (wake : Nat) := (Check.le 90 92).op wake
def prefixCode (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (wake : Nat) :=
  glue a price ++ [dispatch wake]
def next (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (wake : Nat) :=
  cursor a price+(prefixCode a price wake).length
def select (x : Ctrl F P) (wake advance : Nat) :=
  if x.index 92=0 then advance else wake

theorem check (h : Init (2*D.N) prior x trees) (wide : 128≤header t) :
    ∃ y, Runs D.sc D.u (cmd t) x y (D.N*packet t D.u.n+1) ∧
      Checked prior trees x y ∧ y.index 90=1 := by
  obtain ⟨w,c,g⟩ := PortZero.coldRun h.1 wide
  let y := after D.sc w [.lit 90 1]
  have f : Hold w y := by
    refine ⟨?_,fun _ _=>rfl,fun _ _=>rfl,rfl⟩
    intro i k _
    exact set_ne _ _ (by unfold PortZero.fixed at k;omega)
  exact ⟨y,c.seq (straight D.sc D.u w [.lit 90 1]),
    ⟨f.cold wide g.ok,g.kept.trans f,g.found⟩,rfl⟩

theorem relocate (g : Hold x y) (h : Init (2*D.N) prior x trees) (wide : 128≤header t) :
    Init (2*D.N) prior y trees := by
  have a := g.keep 60 (by unfold PortZero.fixed;decide) (by decide)
  have b := g.keep 87 (by unfold PortZero.fixed;decide) (by decide)
  refine ⟨g.cold wide h.1,?_⟩
  rw [a,b]
  exact h.2

theorem jumped (x : Ctrl F P) (pc : Nat) : Hold x (jump x pc) :=
  ⟨fun _ _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,rfl⟩

theorem here (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :
    cursor a price+(glue a price).length=site a price := by
  rw [glue,PortNativePC.codeSite,List.length_append,Cmd.length,site,List.length_singleton,
    Nat.add_assoc]

theorem advance (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (wake : Nat) :
    site a price+1=next a price wake := by
  rw [next,prefixCode,List.length_append,List.length_singleton,←Nat.add_assoc,here]

theorem branch (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd)
    (reject ret wake : Nat) (right gap tail : Program) (u : Input F P) (sc : Scalars P)
    (one : y.index 90=1) :
    ∃ j, Segment (step (body a price reject ret
        (middle a price (prefixCode a price wake ++ right)) gap tail) sc u)
      (jump y (site a price)) (jump y (select y wake (next a price wake))) j ∧ j≤1 := by
  obtain ⟨suf,pos⟩ := PortLaneColdLaunch.placed a price reject ret
    (prefixCode a price wake ++ right) gap tail
  let start := PortController.program
    (PortLaneColdLaunch.before a price ++ PortLaneColdLaunch.insert a price ++ glue a price)
  have len : start.length=site a price := by
    rw [←here]
    unfold start
    rw [progEq,List.length_append,List.length_append,List.length_append,
      PortLaneColdLaunch.insert,Cmd.length,PortLaneColdLaunch.cursor,addr]
    omega
  have codeEq : step (body a price reject ret
      (middle a price (prefixCode a price wake++right)) gap tail) sc u =
      code (start ++ dispatch wake :: (right++suf)) sc u := by
    rw [step,pos,progEq]
    unfold start
    rw [progEq (PortLaneColdLaunch.before a price ++ PortLaneColdLaunch.insert a price ++ glue a price)]
    simp only [prefixCode,List.append_assoc,List.cons_append,List.nil_append]
  rw [codeEq,←len]
  refine ⟨1,?_,Nat.le_refl _⟩
  unfold select
  by_cases zero : y.index 92=0
  · have test : ¬PortChart.test y (.le 90 92) := by rw [PortChart.test,one,zero];omega
    simp only [zero,↓reduceIte]
    rw [←advance,←len]
    exact .go (branchF sc u test start _ wake) (.stay _)
  have test : PortChart.test y (.le 90 92) := by rw [PortChart.test,one];omega
  simp only [zero,↓reduceIte]
  exact .go (branchT sc u test start _ wake) (.stay _)

#print axioms check
#print axioms branch
end PortZeroPC

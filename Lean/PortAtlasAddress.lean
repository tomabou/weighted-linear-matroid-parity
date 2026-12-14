import PortAtlasMov
/-! Compute both ends and the exact dynamic count from the resident
header, by literal unary action only. -/
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}

def pre (t : Table) : List Atom :=
  [.mov 12 10,.get 13 10,.mov 14 (header t),.lit 15 0,.lit 16 0]

def seek (t : Table) :=
  ((PortScanMeta.locate t ;;ₚ block (pre t)) ;;ₚ many 12 8) ;;ₚ
   (hop 13 14 256 ;;ₚ hop 15 14 25)

theorem seekRun (sc : Scalars P) (wide : 128≤header t) (s : Space t u x)
    (a : Arena t u R x) :
    ∃ y, Runs sc u (seek t) x y (407*physical u.n+53) ∧
      Untouched x y 10 21 ∧ y.index 12=vault t u ∧ y.index 13=mark u.n R ∧
      y.index 15=spanShadow u ∧ y.index 16=0 := by
  obtain ⟨v,e,g,k⟩ := PortScanMeta.locateRun sc s
  have := PortScanArena.below t u
  let b := setI (setI (setI (setI (setI v 12 (top t u)) 13 R) 14 (physical u.n)) 15 0) 16 0
  have eq : after sc v (pre t)=b := by
    simp only [pre,after,act]
    rw [k,set_ne _ _ (r:=10) (by decide),k,set_ne _ _ (by omega),g.same _ (by omega),a.first,
      set_ne _ _ (by omega),set_ne _ _ (by omega),g.same _ (by omega),s.dim]
    rfl
  have q := straight sc u v (pre t)
  rw [eq] at q
  let c := setI b 12 (b.index 12+8)
  have m := manyRun sc u b 12 8
  let d := jumped c 13 256 (physical u.n)
  have lo := hopRun sc u c 13 14 256 (by decide) (by decide) (by decide)
  have cm : c.index 14=physical u.n := by
    unfold c b
    rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_ne _ _ (by decide),set_eq]
  rw [cm] at lo
  have hi := hopRun sc u d 15 14 25 (by decide) (by decide) (by decide)
  have dm : d.index 14=physical u.n := by
    unfold d jumped
    rw [set_ne _ _ (by decide),set_ne _ _ (by decide),cm]
  rw [dm] at hi
  let y := jumped d 15 25 (physical u.n)
  refine ⟨y,(((e.seq q).seq m).seq (lo.seq hi)).mono ?_,⟨?_,g.field,g.val,g.res⟩,?_,?_,?_,?_⟩
  · change ((PortScanMeta.fee (physical u.n)+5)+8)+_≤_
    unfold PortScanMeta.fee
    omega
  · intro i l
    unfold y d jumped c b
    repeat rw [set_ne _ _ (by omega)]
    exact g.same i l
  · unfold y d jumped c b
    repeat rw [set_ne _ _ (by decide)]
    rw [set_eq]
    repeat rw [set_ne _ _ (by decide)]
    rw [set_eq];rfl
  · unfold y d jumped c b
    repeat rw [set_ne _ _ (by decide)]
    rw [set_eq]
    repeat rw [set_ne _ _ (by decide)]
    rw [set_eq,Nat.mul_comm _ 256]
    rfl
  · unfold y d jumped c b
    rw [set_ne _ _ (by decide),set_eq]
    repeat rw [set_ne _ _ (by decide)]
    rw [set_eq,Nat.zero_add,Nat.mul_comm _ 25]
    rfl
  · unfold y d jumped c b
    repeat rw [set_ne _ _ (by decide)]
    rw [set_eq]

#print axioms seekRun
end PortAtlas

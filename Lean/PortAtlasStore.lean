import PortAtlasAddress
/-! Both directions preserve all prices, field cells, and caller words
outside the destination and fixed registers 10–21. -/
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

def swap : List Atom := [.mov 17 12,.mov 12 13,.mov 13 17]
def save (t : Table) := (seek t ;;ₚ block swap) ;;ₚ copy
def load (t : Table) := seek t ;;ₚ copy

theorem Copied.start (h : Copied y z p q n) (k : Untouched x y 10 21)
    (a : 21<p) : Copied x z p q n :=
  ⟨fun _ r d=>(h.keep _ r d).trans (k.same _ r),
    fun i l=>(h.wrote i l).trans (k.same _ (by omega)),h.field.trans k.field,
    h.val.trans k.val,h.res.trans k.res⟩

theorem ranges (wide : 128≤header t) (room : vault t u+spanShadow u≤R) :
    21<vault t u ∧ 21<mark u.n R ∧ vault t u+spanShadow u≤mark u.n R := by
  have := PortScanArena.below t u
  unfold vault at *
  unfold mark
  omega

def copyCost (u : Input F P) := 582*physical u.n+57

theorem saveRun (sc : Scalars P) (wide : 128≤header t) (s : Space t u x)
    (a : Arena t u R x) (room : vault t u+spanShadow u≤R) :
    ∃ y, Runs sc u (save t) x y (copyCost u) ∧
      Copied x y (mark u.n R) (vault t u) (spanShadow u) := by
  obtain ⟨v,e,g,b,c,l,h⟩ := seekRun sc wide s a
  let w := setI (setI (setI v 17 (v.index 12)) 12 (v.index 13)) 13 (v.index 12)
  have eq : after sc v swap=w := by
    simp only [swap,after,act]
    rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_eq]
  have move := straight sc u v swap
  rw [eq] at move
  have k : Untouched x w 10 21 := by
    refine ⟨?_,g.field,g.val,g.res⟩
    intro i a
    unfold w; repeat rw [set_ne _ _ (by omega)]
    exact g.same i a
  obtain ⟨lo,hi,sep⟩ := ranges wide room
  obtain ⟨y,m,out⟩ := transfer (x:=w) (n:=spanShadow u) sc u
    (by unfold w;rw [set_ne _ _ (by decide),set_eq,c])
    (by unfold w;rw [set_eq,b])
    (by unfold w;repeat rw [set_ne _ _ (by decide)]
        exact l)
    (by unfold w;repeat rw [set_ne _ _ (by decide)]
        exact h)
    hi lo (.inr sep)
  refine ⟨y,((e.seq move).seq m).mono ?_,out.start k hi⟩
  change (407*physical u.n+53+3)+(spanShadow u*7+1)≤_
  unfold spanShadow copyCost
  omega

theorem loadRun (sc : Scalars P) (wide : 128≤header t) (s : Space t u x)
    (a : Arena t u R x) (room : vault t u+spanShadow u≤R) :
    ∃ y, Runs sc u (load t) x y (copyCost u) ∧
      Copied x y (vault t u) (mark u.n R) (spanShadow u) := by
  obtain ⟨v,e,g,b,c,l,h⟩ := seekRun sc wide s a
  obtain ⟨lo,hi,sep⟩ := ranges wide room
  obtain ⟨y,m,out⟩ := transfer sc u b c l h lo hi (.inl sep)
  refine ⟨y,(e.seq m).mono ?_,out.start g lo⟩
  unfold spanShadow copyCost
  omega

#print axioms saveRun
#print axioms loadRun
end PortAtlas

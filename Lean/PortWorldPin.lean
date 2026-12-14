import PortWorldInit
import PortChartHop

/-! Assign the fresh clone floor after the four wide banks and
temporary tournament zone. No linear-time literal is hardwired. -/
namespace PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}

open PortChart.Replay (hop hopRun jumped)
open PortCold (Sealed)
def pin : Cmd := (block [.mov 86 11,.mov 60 97] ;;ₚ hop 60 1 48) ;;ₚ block [.mov 11 86]

structure Same (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<58 ∨ 97≤i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem Same.trans {a b c : Ctrl F P} (k : Same a b) (l : Same b c) : Same a c :=
  ⟨fun i f=>(l.keep i f).trans (k.keep i f),l.val.trans k.val,l.field.trans k.field,l.res.trans k.res⟩

theorem pinRun (h : Padded prior y trees) (wide : 128≤header t) (marks : Sealed y) :
    ∃ z,Runs D.sc D.u pin y z (51*D.N+5) ∧ Prepared prior z trees ∧ Same y z := by
  let a := setI (setI y 86 (y.index 11)) 60 (y.index 97)
  let b := jumped a 60 48 (a.index 1)
  let c := setI b 11 (b.index 86)
  have p : Runs D.sc D.u (block [.mov 86 11,.mov 60 97]) y a 2 :=
    straight _ _ _ _
  have q : Runs D.sc D.u (hop 60 1 48) a b (a.index 1*(48+3)+2) :=
    hopRun _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have r : Runs D.sc D.u (block [.mov 11 86]) b c 1 := straight _ _ _ _
  have dim : a.index 1=D.N := h.heap.dim
  have held (i : Nat) (l : i≠60) (e : i≠86) : c.index i=y.index i := by
    by_cases z : i=11
    · subst i;rfl
    rw [show c=setI b 11 (b.index 86) from rfl,set_ne _ _ z,show b=jumped a 60 48 (a.index 1) from rfl,
      jumped,set_ne _ _ z,set_ne _ _ l,show a=setI (setI y 86 (y.index 11)) 60 (y.index 97) from rfl,
      set_ne _ _ l,set_ne _ _ e]
  have same : Same y c := ⟨fun i g=>held i (by omega) (by omega),rfl,rfl,rfl⟩
  have hot := h.paddedNext wide same.keep (held 70 (by decide) (by decide))
    (held 80 (by decide) (by decide)) (held 82 (by decide) (by decide)) same.val same.field same.res
  refine ⟨c,((p.seq q).seq r).mono (by rw [dim];omega),⟨hot,?_,?_⟩,same⟩
  · intro i lo hi
    exact (same.keep _ (by omega)).trans (marks i lo hi)
  change y.index 97+a.index 1*48=x.index 2+560*D.N
  have near : y.index 97=x.index 2+512*D.N := h.heap.finish
  omega

def reserve (t : Table) := pin ;;ₚ PortLaneColdFloor.program t
def reserveFee (D : Job F P) := 51*D.N+5+(PortScanMeta.fee D.N+4*D.N+40)

theorem reserveRun (h : Padded prior y trees) (wide : 128≤header t) (marks : Sealed y) :
    ∃ z,Runs D.sc D.u (reserve t) y z (reserveFee D) ∧ Init (2*D.N) prior z trees ∧ Same y z := by
  obtain ⟨a,p,j,k⟩ := pinRun h wide marks
  obtain ⟨c,v,e,f,g,l,m,b,d,r⟩ := initialise j wide (Nat.le_refl (2*D.N))
  exact ⟨c,p.seq v,⟨e,f,g,l⟩,k.trans ⟨fun i hi=>m i (by omega) (by omega),b,d,r⟩⟩

#print axioms pinRun
#print axioms reserveRun
end PortWorld

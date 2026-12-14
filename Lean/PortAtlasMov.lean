import PortAtlasBackup
/-! A fixed forward copier over disjoint ranges, field and prices untouched. -/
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


def byte : List Atom := [.get 17 12,.save 13 17,.inc 12,.inc 13,.dec 15]
def copy := loop (.le 15 16) (block byte)

structure Copied (x y : Ctrl F P) (s d n : Nat) : Prop where
  keep : ∀ i, (i<10 ∨ 21<i) → (i<d ∨ d+n≤i) → y.index i=x.index i
  wrote : ∀ i, i<n → y.index (d+i)=x.index (s+i)
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem transfer (sc : Scalars P) (u : Input F P) (src : x.index 12=p) (dst : x.index 13=q)
    (len : x.index 15=n) (zero : x.index 16=0) (lo : 21<p) (hi : 21<q)
    (sep : p+n≤q ∨ q+n≤p) :
    ∃ y, Runs sc u copy x y (n*7+1) ∧ Copied x y p q n := by
  let I : Nat → Ctrl F P → Prop := fun a y =>
    y.index 12=p+a ∧ y.index 13=q+a ∧ y.index 15=n-a ∧
    y.index 16=0 ∧ Copied x y p q a
  suffices step : ∀ a, a<n → ∀ y, I a y →
      ¬test y (.le 15 16) ∧ ∃ z, Runs sc u (block byte) y z 5 ∧ I (a+1) z by
    have init : I 0 x := ⟨src,dst,len,zero,
      fun _ _ _=>rfl,fun i l=>by omega,rfl,rfl,rfl⟩
    obtain ⟨z,run,_,_,_,_,out⟩ := iterate I init step
      (fun y h=> by change y.index 15≤y.index 16;rw [h.2.2.1];omega)
    exact ⟨z,run,out⟩
  intro a lim y h
  obtain ⟨s,d,l,c,g⟩ := h
  have read := g.keep (p+a) (by omega) (by omega)
  let z := setI (setI (setI (setI (setI y 17 (x.index (p+a))) (q+a)
    (x.index (p+a))) 12 (p+a+1)) 13 (q+a+1)) 15 (n-a-1)
  have eq : after sc y byte=z := by
    simp only [byte,after,act]
    rw [s,read,set_ne _ _ (by decide),d,set_eq,
      set_ne _ _ (by omega),set_ne _ _ (by decide),s,
      set_ne _ _ (by decide),set_ne _ _ (by omega),set_ne _ _ (by decide),d,
      set_ne _ _ (by decide),set_ne _ _ (by decide),set_ne _ _ (by omega),
      set_ne _ _ (by decide),l]
  have r := straight sc u y byte
  rw [eq] at r
  refine ⟨by change ¬y.index 15≤y.index 16;omega,z,r,?_,?_,?_,?_,
    ?_,?_,g.field,g.val,g.res⟩
  · unfold z;rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_eq];omega
  · unfold z;rw [set_ne _ _ (by decide),set_eq];omega
  · unfold z;rw [set_eq];omega
  · unfold z;repeat rw [set_ne _ _ (by omega)]
    exact c
  · intro i ri di
    unfold z;repeat rw [set_ne _ _ (by omega)]
    exact g.keep i ri (by omega)
  · intro i il
    unfold z
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega)]
    by_cases e : i=a
    · subst i;rw [set_eq]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
    exact g.wrote _ (by omega)

#print axioms transfer
end PortAtlas

import PortClipInputs
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One fixed code site handles both orientations and tests the physical
denominator before inversion. Scratch 10..29 is transient; the complete
caller-owned arena survives, even if the rank edit triggers a reset. -/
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

open PortRoster (Roster Layout Encoded Slot)
open PortChart.Replay (Untouched)
variable {p : Nat} {r : Roster} {b : Shelf F}

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem safe (v : Untouched x y 10 29) (lay : Layout t u x) (h : Live t u s x) :
    Returned t u s x y := by
  obtain ⟨a,_,_,c⟩ := PortRoster.bounds t u
  have b := (PortScanArena.below t u).1
  have f : header t+8≤directory t u.n+physical u.n*9 :=
    Nat.le_trans b (Nat.le_add_right _ _)
  have g := lay.room
  have ample : 29<x.index (header t+1) := by omega
  refine ⟨StencilPivotWindow.keep h ?_ (fun i _=>congrFun v.field i),
    ⟨Nat.le_of_eq (v.same 2 (by decide)).symm,fun i _ _=>congrFun v.field i,
      ⟨v.same _ (by omega),v.same _ (by omega)⟩,
      fun i lo _=>v.same _ (by omega),Nat.le_of_eq (v.same _ (by omega)).symm⟩,
    v.val,v.res⟩
  intro i hi
  change i<7 ∨ i=9 ∨ (_ ∧ _) ∨ x.index (header t+1)≤i at hi
  exact v.same _ (by omega)

def act (a : Recipe .rect (2*l) (4*l+1)) (rev : Bool) :=
  give rev ;;ₚ oriented a rev
def cmd (a : Recipe .rect (2*l) (4*l+1)) :=
  head a.tab ;;ₚ PortRoster.choose (fun tag=>act a (!(Slot.rows false tag)))
def cost (a : Recipe .rect (2*l) (4*l+1)) (n j : Nat) :=
  49*physical n+45+amount a n j

theorem run (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P)
    (lay : Layout a.tab u x) (h : Live a.tab u s x) (inp : Feed a.tab u c p x)
    (e : Encoded a.tab u (PortRoster.Stem.mark r b c) x)
    (stem : c.stem=some p) (ne : c.tip≠c.bud) (ok : Valid u.n s (key b c p)) :
    ∃ y s₂ j, Runs sc u (cmd a) x y (cost a u.n j) ∧
      FiveStoreBudget.tick (width u.n) s (edit (eval s) c (key b c p))=some (s₂,j) ∧
      Returned a.tab u s₂ x y := by
  obtain ⟨w,st,fix,keys,ptr,read⟩ := headRun sc lay e inp
  obtain ⟨z,g,lo,data⟩ := giveRun sc (inp.keep fix) ptr b
  have keep : Untouched x z 10 29 :=
    ⟨fun i b=>(lo.same i b).trans (fix.same i (by omega)),lo.field.trans fix.field,
      lo.val.trans fix.val,lo.res.trans fix.res⟩
  have before := safe keep lay h
  obtain ⟨y,s₂,j,op,ed,v⟩ := perform a sc before.buffer data ok
  have selected : Runs sc u (act a (!(Slot.rows false (Slot.ofCode (w.index 19))))) w y
      (6+amount a u.n j) := by
    rw [read,Slot.decode,sideOf b c p r stem ne]
    exact g.seq op
  have choose := PortRoster.chooseRun (f:=fun tag=>act a (!(Slot.rows false tag))) keys selected
  exact ⟨y,s₂,j,(st.seq choose).mono (by unfold cost;omega),ed,
    v.buffer,before.frame.trans v.frame,v.value.trans before.value,v.result.trans before.result⟩

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Returned.arena {R : Nat} (h : Returned t u s x y) (a : PortScanArena.Arena t u R x) :
    PortScanArena.Arena t u R y ∧
      (∀ i, PortFreshBank.top t u≤i → i<PortScanArena.limit u.n R → y.index i=x.index i) ∧
      ∀ i, RollRoute.reserve t≤i → i<PortScanArena.limit u.n R → y.field i=x.field i := by
  have lo : directory t u.n+physical u.n*9≤PortFreshBank.top t u :=
    (PortScanArena.below t u).2.2.2
  have k : R≤PortScanArena.limit u.n R := Nat.le_add_right _ _
  have above := a.above
  have fixed (i : Nat) (b : PortFreshBank.top t u≤i) (e : i<PortScanArena.limit u.n R) :
      y.index i=x.index i := h.frame.free _ (Nat.le_trans lo b) (Nat.lt_of_lt_of_le e a.safe)
  exact ⟨⟨above,Nat.le_trans a.safe h.frame.base,(fixed _ (by omega) (by omega)).trans a.first,
      (fixed _ (by omega) (by omega)).trans a.last⟩,fixed,
      fun i b e=>h.frame.keep i b (Nat.lt_of_lt_of_le e a.safe)⟩

#print axioms run
#print axioms Returned.arena
end PortClip

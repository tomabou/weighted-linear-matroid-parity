import PortCopyFrame
import PortChartGaugeControl
import PortChartGaugePut
/-! Append the two real gate labels to the existing ungrouped list.
Orientation does not matter: the next code reads sides from the
material roster. No row/column classification oracle is invoked. -/
namespace PortCopyWalk
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortGauge.Form (Patch fixed write writeRun)
open PortGauge.Reroll (control seek seekRun controlFloor seekFee)
open PortChart.Replay (Untouched many manyRun)
open PortTwin (tip bud)
open PortCopyRoster (stream Header)
open ParityPeelPass (Gate)
open PeelArray (Block)
open TensorBlocks (Table)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n Z H T : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {L : List Nat}


def extra : List (Gate Nat) → List Nat
  | [] => []
  | p::ps => tip p :: bud p :: extra ps

theorem count (ps : List (Gate Nat)) : (extra ps).length=2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [extra,List.length_cons,List.length_cons,ih,List.length_cons];omega

theorem split (ps : List (Gate Nat)) :
    (extra ps).Perm (ps.map Gate.col++ps.map Gate.row) := by
  induction ps with
  | nil => exact .refl _
  | cons p ps ih =>
    have eq : [tip p,bud p].Perm [p.col,p.row] := by
      cases e:p.tipRow
      · simp [tip,bud,e]
      · simpa [tip,bud,e] using List.Perm.swap p.col p.row []
    refine (eq.append ih).trans ?_
    simp only [List.map_cons,List.cons_append,List.nil_append]
    exact .cons _ (List.perm_middle.symm)

theorem shifted (d : stream N x J ps) (w : Patch x y T E) (hi : E≤J) (lo : 49≤J) :
    stream N y J ps := by
  induction ps generalizing J with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨⟨?_,?_,?_,d.1.row,d.1.col⟩,ih d.2 (by omega) (by omega)⟩
    · exact (w.high lo (.inr hi)).trans d.1.tip
    · exact (w.high (by omega) (.inr (by omega))).trans d.1.bud
    exact (w.high (by omega) (.inr (by omega))).trans d.1.mode

def read : List Atom := [.get 31 30,.inc 30,.inc 28]
def emit := block read ;;ₚ write 31 1
def card := emit ;;ₚ emit ;;ₚ many 30 5
def loopAll := loop (.le 41 30) card

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem emitRun (sc : Scalars P) (u : Input F P) (lo : 49≤T)
    (fromAt : x.index 30=J) (toAt : x.index 27=T) (len : x.index 28=n) :
    ∃ y,Runs sc u emit x y 5 ∧ Patch x y T (T+1) ∧
      y.index 27=T+1 ∧ y.index 30=J+1 ∧ y.index 28=n+1 ∧ y.index T=x.index J := by
  let v:=after sc x read
  have q : Runs sc u (block read) x v 3:=straight sc u x _
  have f : Patch x v T (T+1) := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i m _
    unfold fixed at m
    simp only [v,read,after,act];repeat rw [set_ne _ _ (by omega)]
  have pos : v.index 27=T:=by simp [v,read,after,act,setI,put,toAt]
  obtain ⟨y,r,p,a,b,w⟩ := writeRun sc u 31 1 pos lo
  refine ⟨y,q.seq r,f.trans p,a,?_,?_,?_⟩
  · rw [w 30 (by decide) (by omega)];simp [v,read,after,act,setI,put,fromAt]
  · rw [w 28 (by decide) (by omega)];simp [v,read,after,act,setI,put,len]
  rw [b]
  simp [v,read,after,act,setI,put,fromAt]

theorem cardRun (sc : Scalars P) (u : Input F P) (lo : 49≤T) (hi : T+2≤J)
    (fromAt : x.index 30=J) (toAt : x.index 27=T) (len : x.index 28=n)
    (d : Header N x J p) :
    ∃ y,Runs sc u card x y 15 ∧ Patch x y T (T+2) ∧
      y.index 27=T+2 ∧ y.index 30=J+7 ∧ y.index 28=n+2 ∧
      y.index T=tip p ∧ y.index (T+1)=bud p := by
  obtain ⟨v,r,f,a,b,c,e⟩:=emitRun sc u lo fromAt toAt len
  obtain ⟨w,s,g,q,k,j,m⟩:=emitRun sc u (by omega) b a c
  let y:=setI w 30 (w.index 30+5)
  have h : Patch w y T (T+2) :=
    ⟨fun _ l _ => set_ne _ _ (by unfold fixed at l;omega),rfl,rfl,rfl⟩
  refine ⟨y,r.seq (s.seq (manyRun sc u w 30 5)),(f.append g (by omega) (by omega)).trans h,?_,?_,?_,?_,?_⟩
  · exact (set_ne _ _ (by decide : (27:Nat)≠30)).trans q
  · unfold y;rw [set_eq,k]
  · exact (set_ne _ _ (by decide : (28:Nat)≠30)).trans j
  · exact ((set_ne _ _ (by omega : T≠30)).trans (g.high lo (.inl (by omega)))).trans (e.trans d.tip)
  exact ((set_ne _ _ (by omega : T+1≠30)).trans m).trans
    ((f.high (by omega) (.inr (by omega))).trans d.bud)

#print axioms cardRun
end PortCopyWalk

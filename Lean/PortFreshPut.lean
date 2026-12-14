import PortFreshStream

/-! Check exactly two resident slot classes and store the base of a
pair only if both are empty and the phase quota has not been filled. -/
namespace PortFreshBank
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (quota queue clear)
open ParityPriceDigits (count)
open StencilPort (header)
open TensorBlocks (Table)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j p n : Nat} {R C xs : List Nat} {r : Roster}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]


def emit := block [.save 10 13,.inc 10,.inc 14]
def fetch := block [.get 17 12,.mov 18 12,.inc 18,.get 18 18]
def walk := block [.inc 12,.inc 12,.inc 13,.inc 13]
def decidePair := fork (.le 15 14) skip (fork (.le 17 11) (fork (.le 18 11) emit skip) skip)
def body := fetch ;;ₚ decidePair ;;ₚ walk

theorem emitRun (sc : Scalars P) (v : Place t u x i xs) (room : xs.length<cap u) :
    ∃ y, Runs sc u emit x y 3 ∧ Frame t u x y ∧ Place t u y i (xs++[i]) := by
  let p := base t u+1+xs.length
  let a := setI x p (2*i)
  let w := setI a 10 (p+1)
  let y := setI w 14 (xs.length+1)
  have b := before t u
  have lo : base t u<p := by unfold p;omega
  have hi : p<top t u := by unfold p top;omega
  have e : Runs sc u emit x y 3 := by
    have g := straight sc u x [.save 10 13,.inc 10,.inc 14]
    have eq : after sc x [.save 10 13,.inc 10,.inc 14]=y := by
      simp only [after,act,v.out,v.raw,set_ne _ _ (show 10≠base t u+1+xs.length by omega),
        set_ne _ _ (show 14≠base t u+1+xs.length by omega),set_ne _ _ (show 14≠10 by decide),v.filled]
      rfl
    rw [eq] at g
    exact g
  have fix (j : Nat) (a : j≠10) (c : j≠14) (d : j≠p) : y.index j=x.index j := by
    unfold y w
    rw [set_ne _ _ c,set_ne _ _ a]
    exact set_ne _ _ d
  have keep : Frame t u x y := ⟨fun j l d=>fix _ (by omega) (by omega) (by omega),rfl,rfl,rfl⟩
  have new : y.index p=2*i := by
    unfold y w
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
    exact set_eq _ _ _
  refine ⟨y,e,keep,?_,(fix _ (by decide) (by decide) (by omega)).trans v.zero,
    (fix _ (by decide) (by decide) (by omega)).trans v.point,
    (fix _ (by decide) (by decide) (by omega)).trans v.raw,?_,
    (fix _ (by decide) (by decide) (by omega)).trans v.lim,
    (fix _ (by omega) (by omega) (by omega)).trans v.dim,
    (fix _ (by omega) (by omega) (by omega)).trans v.ptr,?_⟩
  · rw [List.length_append,List.length_cons,List.length_nil,Nat.add_assoc]
    change p+1=_
    unfold p
    omega
  · rw [List.length_append,List.length_cons,List.length_nil]
    rfl
  exact v.cells.append (fun j a d=>fix _ (by omega) (by omega) (by unfold p;omega)) new

theorem fetchRun (sc : Scalars P) (v : Place t u x i xs) :
    ∃ y, Runs sc u fetch x y 4 ∧ Untouched x y 17 18 ∧
      y.index 17=x.index (extent t u+2*i) ∧ y.index 18=x.index (extent t u+(2*i+1)) := by
  have b := PortRoster.bounds t u
  let y := after sc x [.get 17 12,.mov 18 12,.inc 18,.get 18 18]
  refine ⟨y,straight sc u x _,⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i hi
    simp only [y,after,act,set_ne _ _ (show i≠17 by omega),set_ne _ _ (show i≠18 by omega)]
  · change x.index (x.index 12)=_
    rw [v.point]
  let w := setI x 17 (x.index (x.index 12))
  let a := setI (setI w 18 (x.index 12)) 18 (x.index 12+1)
  change a.index (x.index 12+1)=_
  unfold a w
  rw [v.point,set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),Nat.add_assoc]

theorem walkRun (sc : Scalars P) (v : Place t u x i xs) :
    ∃ y, Runs sc u walk x y 4 ∧ Frame t u x y ∧ Place t u y (i+1) xs := by
  have b := before t u
  let y := after sc x [.inc 12,.inc 12,.inc 13,.inc 13]
  have k (j : Nat) (a : j≠12) (c : j≠13) : y.index j=x.index j := by
    simp only [y,after,act,set_ne _ _ a,set_ne _ _ c]
  refine ⟨y,straight sc u x _,⟨fun j h _=>k _ (by omega) (by omega),rfl,rfl,rfl⟩,
    v.out,v.zero,?_,?_,v.filled,v.lim,(k _ (by omega) (by omega)).trans v.dim,
    (k _ (by omega) (by omega)).trans v.ptr,fun j l h=> (k _ (by omega) (by omega)).trans
      (v.cells j l h)⟩
  · change x.index 12+1+1=_
    have := v.point
    omega
  change x.index 13+1+1=_
  have := v.raw
  omega

theorem decideRun (sc : Scalars P) (v : Place t u x i xs)
    (go : Bool) (ok : go=true ↔ x.index 17=0 ∧ x.index 18=0) :
    ∃ y, Runs sc u decidePair x y 8 ∧ Frame t u x y ∧
      Place t u y i (next (cap u) i xs go) := by
  have z := v.zero
  have l := v.lim
  have c := v.filled
  have a := Runs.skip sc u x
  unfold next
  split
  · exact ⟨x,(Runs.yes (d:=.le 15 14) (by rw [test];omega) a _).mono (by decide),.refl _ _ _,v⟩
  have no : ¬test x (.le 15 14) := by rw [test];omega
  split
  · rename_i full h
    obtain ⟨r,s⟩ := ok.mp h
    obtain ⟨y,k,f,p⟩ := emitRun sc v (by omega)
    exact ⟨y,(Runs.no no (Runs.yes (d:=.le 17 11) (by rw [test];omega)
      (Runs.yes (d:=.le 18 11) (by rw [test];omega) k _) _) _).mono (by decide),f,p⟩
  rename_i full h
  by_cases hit : x.index 17=0
  · have miss : x.index 18≠0 := fun b=>h (ok.mpr ⟨hit,b⟩)
    exact ⟨x,(Runs.no no (Runs.yes (d:=.le 17 11) (by rw [test];omega)
      (Runs.no (d:=.le 18 11) (by rw [test];omega) a _) _) _).mono (by decide),.refl _ _ _,v⟩
  exact ⟨x,(Runs.no no (Runs.no (d:=.le 17 11) (by rw [test];omega) a _) _).mono
    (by decide),.refl _ _ _,v⟩

#print axioms emitRun
#print axioms fetchRun
#print axioms walkRun
#print axioms decideRun
end PortFreshBank

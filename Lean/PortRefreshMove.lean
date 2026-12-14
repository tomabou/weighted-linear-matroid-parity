import PortRefreshShift

/-! Single scalar weight move on the exact RAM. No initial zero
word, size order or distinct-bank assumption is used. -/
namespace PortRefresh
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}
open PortArm (owner slot pointer Directory)
open PortArm.Donor (Tagged)
open PortRoster (Roster Encoded Shows Slot)
open PortRoster.Stem (encode)
open PortChart.Exit (Station Books)
open PortScanArena (mark Arena)
open PortChart.Exit.Sweeper (scheduling stageEq deckSize axisCol)
open PortChart.Replay (hop jumped hopRun Untouched)
variable {r : Roster} {h₀ : Books P} {L : Nat}
open PortScrub (atRun atStep)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
open ParityPrice (Lex)
open PortDeadlineMerge (key)
variable {rev : Bool} {m d : Nat}

def scale {T : Type} [Neg T] (rev : Bool) (v : T) := if rev then -v else v

def move (rev : Bool) : List Atom :=
  [.subW (.ptr 13) (.ptr 12) (.ptr 12),
    if rev then .subW (.ptr 13) (.ptr 13) (.ptr 12) else .addW (.ptr 13) (.ptr 13) (.ptr 12),
    .inc 12,.inc 13]

structure Moved (x y : Ctrl F P) (rev : Bool) : Prop where
  keep : ∀ i,i≠12 → i≠13 → y.index i=x.index i
  src : y.index 12=x.index 12+1
  dst : y.index 13=x.index 13+1
  field : y.field=x.field
  res : y.result=x.result
  vals : ∀ i,i≠x.index 13 → y.value i=x.value i
  copy : y.value (x.index 13)=scale rev (x.value (x.index 12))

theorem moveRun (sc : Scalars P) (u : Input F P) (rev : Bool) (x : Ctrl F P)
    (ne : x.index 12≠x.index 13) :
    ∃ y,Runs sc u (block (move rev)) x y 4 ∧ Moved x y rev := by
  cases rev <;> refine ⟨_,straight sc u x _,?_,rfl,rfl,rfl,rfl,?_,?_⟩
  all_goals first
    | intro i a b; simp [move,after,act,setI,setV,Adr.atReg,put,a,b]
    | intro i a; simp [move,after,act,setI,setV,Adr.atReg,put,a]
    | simp [move,after,act,setI,setV,Adr.atReg,put,scale,ne] <;> grind only

def twin (rev : Bool) := block (move rev) ;;ₚ block (move rev)

structure Twin (x y : Ctrl F P) (m d : Nat) (rev : Bool) : Prop where
  keep : ∀ i,i≠12 → i≠13 → y.index i=x.index i
  src : y.index 12=m+2
  dst : y.index 13=d+2
  field : y.field=x.field
  res : y.result=x.result
  vals : ∀ i,i<d ∨ d+2≤i → y.value i=x.value i
  copy : key y d=scale rev (key x m)

theorem twinRun (sc : Scalars P) (u : Input F P) (rev : Bool) {x : Ctrl F P}
    (src : x.index 12=m) (dst : x.index 13=d) (apart : m+2≤d ∨ d+2≤m) :
    ∃ y,Runs sc u (twin rev) x y 8 ∧ Twin x y m d rev := by
  obtain ⟨z,k,a⟩ := moveRun sc u rev x (by omega)
  have sm := a.src.trans (congrArg Nat.succ src)
  have sd := a.dst.trans (congrArg Nat.succ dst)
  obtain ⟨y,l,b⟩ := moveRun sc u rev z (by omega)
  refine ⟨y,k.seq l,fun i p q=>(b.keep i p q).trans (a.keep i p q),
    by rw [b.src,sm],by rw [b.dst,sd],b.field.trans a.field,b.res.trans a.res,
    fun i hi=>(b.vals _ (by omega)).trans (a.vals _ (by omega)),?_⟩
  have first := a.copy
  have second := b.copy
  rw [src,dst] at first
  rw [sm,sd,a.vals _ (by omega)] at second
  unfold key
  rw [second,b.vals d (by omega),first]
  cases rev <;> rfl

#print axioms moveRun
#print axioms twinRun

end PortRefresh

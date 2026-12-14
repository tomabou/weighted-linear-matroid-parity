import PortSignPoint
/-! Decode the actual old-source words on a new gate card; orientation can
be different on each gate and is not supplied to the program. -/
namespace PortSignInstall
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortGauge.Deck (value)
open PortGauge.Cache (raw)
open PortChart.Replay (Untouched hop hopRun jumped)
open ParityPrice (Lex)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {g : Nat→Nat} {s : Nat→Bool} {f : Nat→Lex P} {ks ys xs : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {w : Lex P}
open ParityPeelPass (Gate)
open ParityInstall (Tags)
variable {a : Tags Nat} {m₀ : Nat→Nat} {e : Gate Nat} {es : List (Gate Nat)}

structure GateData (x : Ctrl F P) (N J : Nat) (e : Gate Nat) (a : Tags Nat)
    (m₀ : Nat→Nat) : Prop where
  tip : x.index J=PortTwin.tip e
  bud : x.index (J+1)=PortTwin.bud e
  mode : x.index (J+2)=(!e.tipRow).toNat
  src : x.index (J+4)=a.src e.row
  mate : x.index (J+5)=m₀ (a.src e.row)
  rows : e.row<N
  cols : e.col<N
  r : a.src e.row<N
  c : m₀ (a.src e.row)<N

theorem GateData.move (h : GateData x N J e a m₀) (d : Change x y T D N)
    (lo : 49≤T) (hi : T+2*N≤J) : GateData y N J e a m₀ :=
  ⟨(d.ix _ (by omega) (by omega)).trans h.tip,(d.ix _ (by omega) (by omega)).trans h.bud,
   (d.ix _ (by omega) (by omega)).trans h.mode,(d.ix _ (by omega) (by omega)).trans h.src,
   (d.ix _ (by omega) (by omega)).trans h.mate,h.rows,h.cols,h.r,h.c⟩

def target (e : Gate Nat) (col : Bool) := if col then e.col else e.row
def origin (a : Tags Nat) (m₀ : Nat→Nat) (e : Gate Nat) (col : Bool) :=
  if col then m₀ (a.src e.row) else a.src e.row

def pull (col : Bool) : List Atom :=
  [.get 31 35,.mov 27 35,.inc 27,.get 33 27,.inc 27,.get 29 27,.lit 30 col.toNat,
    .inc 27,.inc 27] ++ (if col then [.inc 27] else []) ++ [.get 32 27]
def useBud := block [.mov 31 33]
def pick (col : Bool) := block (pull col) ;;ₚ equal 29 30 (block []) useBud

theorem pullRun (sc : Scalars P) (u : Input F P) (col : Bool) (lo : 49≤J)
    (cur : x.index 35=J) (h : GateData x N J e a m₀) :
    ∃y,Runs sc u (block (pull col)) x y 11 ∧ Untouched x y 27 33 ∧
      y.index 31=PortTwin.tip e ∧ y.index 33=PortTwin.bud e ∧
      y.index 29=(!e.tipRow).toNat ∧ y.index 30=col.toNat ∧
      y.index 32=origin a m₀ e col := by
  refine ⟨_,(straight sc u x (pull col)).mono (by cases col <;> decide),
    ⟨?_,by cases col <;> rfl,by cases col <;> rfl,by cases col <;> rfl⟩,?_⟩
  · intro j b
    cases col <;> simp [pull,after,act,setI,put,show j≠27 by omega,show j≠29 by omega,
      show j≠30 by omega,show j≠31 by omega,show j≠32 by omega,show j≠33 by omega]
  all_goals
    have far (i j : Nat) (k : j<49) : J+i≠j := by omega
    have seen : x.index (J+4)=a.src e.row ∧ x.index (J+5)=m₀ (a.src e.row) := ⟨h.src,h.mate⟩
    cases col <;> simp [pull,after,act,setI,put,cur,h.tip,h.bud,h.mode,seen,
      origin,fun i=>far i 27 (by decide),fun i=>far i 31 (by decide)] <;> grind only

theorem pickRun (sc : Scalars P) (u : Input F P) (col : Bool) (lo : 49≤J)
    (cur : x.index 35=J) (h : GateData x N J e a m₀) :
    ∃y,Runs sc u (pick col) x y 15 ∧ Untouched x y 27 33 ∧
      y.index 31=target e col ∧ y.index 32=origin a m₀ e col := by
  obtain ⟨z,p,f,l,r,b,c,m⟩ := pullRun sc u col lo cur h
  by_cases eq : z.index 29=z.index 30
  · have now : Runs sc u (block []) z z 0 := straight sc u z _
    refine ⟨z,(p.seq (Runs.eq eq now useBud)).mono (by decide),f,?_,m⟩
    rw [b,c] at eq
    cases col <;> cases s : e.tipRow <;> simp [PortTwin.tip,target,s,l] at eq ⊢
  have now : Runs sc u useBud z (setI z 31 (z.index 33)) 1 := straight sc u z _
  refine ⟨_,(p.seq (Runs.ne eq now (block []))).mono (by decide),
    ⟨fun j m=>(set_ne _ _ (by omega)).trans (f.same j m),f.field,f.val,f.res⟩,?_,m⟩
  rw [b,c] at eq
  rw [set_eq,r]
  cases col <;> cases s : e.tipRow <;> simp [PortTwin.bud,target,s] at eq ⊢

#print axioms GateData.move
#print axioms pullRun
#print axioms pickRun

end PortSignInstall

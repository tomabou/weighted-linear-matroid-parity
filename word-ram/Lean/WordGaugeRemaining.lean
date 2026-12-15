import WordGaugeForked
import WordGaugeWake
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Double
open ParityUnits WordOrbit.Stamp.Arm
variable {U : Units g.desk.s.g Nat} {c z e l : Nat}

structure Valid (N : Nat) (g : Birth F P) (U : Units g.desk.s.g Nat) : Prop where
  prev : U.prev=g.desk.s.prev
  live : ∀i,g.desk.s.g.role i=.plus → i∈g.desk.shelf.axes
  scope : ∀i∈g.desk.shelf.axes,i<N

def left (N : Nat) (U : Units g.desk.s.g Nat) (i : Nat) :=
  (List.range N).filter (fun j=>decide (U.depth (g.desk.s.g.block j)≤U.depth (g.desk.s.g.block i)))

def here (N : Nat) (U : Units g.desk.s.g Nat) (i l : Nat) :=
    i=N ∨ (g.desk.s.g.role i=.plus ∧ (left (g:=g) N U i).length≤l)
def point (g : Birth F P) (N i : Nat) :=
  if i=N then N else (g.desk.s.prev (g.desk.s.g.block i)).getD N

def wanted (N : Nat) (U : Units g.desk.s.g Nat) (c k : Nat) :=
  if c=N then 0 else hit U k c

theorem initial (s : g.desk.s.g.role i=.plus) : here (g:=g) N U i N :=
  .inr ⟨s,Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)⟩

theorem ended (v : Valid N g U) (q : here (g:=g) N U c 0) : c=N := by
  rcases q with h|⟨s,l⟩
  · exact h
  have m : c∈left (g:=g) N U c:=by simp [left,v.scope _ (v.live _ s)]
  exact False.elim (by have := List.length_pos_of_mem m;omega)

theorem decrease (v : Valid N g U) (q : here (g:=g) N U c (l+1)) :
    here (g:=g) N U (point g N c) l := by
  by_cases done:c=N
  · exact .inl (by simp [point,done])
  obtain ⟨s,t⟩:=q.resolve_left done
  unfold point;rw [ite_eq_right done,←v.prev]
  cases h:U.prev (g.desk.s.g.block c) with
  | none=>exact .inl rfl
  | some d=>
    obtain ⟨r,lt⟩:=U.parent _ _ s h
    have nc : c∉left (g:=g) N U d:=by simp [left,Nat.not_le.mpr lt]
    have sub : c::left (g:=g) N U d ⊆ left (g:=g) N U c:=by
      intro i m
      rcases List.mem_cons.mp m with rfl|m
      · simp [left,v.scope _ (v.live _ s)]
      simp [left] at m ⊢;omega
    have len:=ParityDefect.subset_bound
      (List.nodup_cons.mpr ⟨nc,List.Nodup.sublist List.filter_sublist List.nodup_range⟩) sub
    rw [List.length_cons] at len
    exact .inr ⟨r,by rw [Option.getD_some];omega⟩

theorem formula (v : Valid N g U) (q : here (g:=g) N U c l) (k : Nat) :
    (block g c=k+1 → wanted (g:=g) N U c k=c+1 ∧ wanted (g:=g) N U (point g N c) k=0) ∧
    (block g c≠k+1 → wanted (g:=g) N U c k=wanted (g:=g) N U (point g N c) k) := by
  by_cases done:c=N
  · have off:c∉g.desk.shelf.axes:=fun m=>by have:=v.scope _ m;omega
    unfold point block;rw [ite_eq_left done,ite_eq_right off];grind
  have s:=(q.resolve_left done).1
  unfold block point wanted
  rw [ite_eq_left (v.live _ s),ite_eq_right done,ite_eq_right done,←v.prev,unfoldHit s]
  cases e:U.prev (g.desk.s.g.block c) with
  | none=>simp
  | some d=>
    obtain ⟨r,lt⟩:=U.parent _ _ s e
    have ne : d≠N:=Nat.ne_of_lt (v.scope _ (v.live _ r))
    simp only [Option.getD_some,ite_eq_right ne,Nat.succ.injEq]
    constructor
    · intro eq;subst k;exact ⟨ite_eq_left rfl,under r lt⟩
    intro eq;grind

#print axioms formula
end Double
end WordRAM.Native.Low32.Chrono
